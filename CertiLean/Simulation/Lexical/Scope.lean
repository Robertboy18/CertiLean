/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Jump.Erased
public import CertiLean.Simulation.Locals.Store

/-!
# Lexical scope at recursive entries

The concrete runtime retains bindings written in enclosing and previously
visited blocks. Generated C does not: a selected join body can read only the
locals captured by its lexical LCNF scope and its newly bound parameters.

This module records that distinction independently of the execution induction.
It provides:

* componentwise lexical-scope extension;
* generated-local read boundaries restricted to the variables admitted by one
  lexical scope.

These certificates let a jump enter the exact lowering state recovered from
the generated join body instead of reusing the caller's lowering state.
-/

@[expose] public section

namespace CertiLean.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement

/-- Componentwise containment between two lexical scopes. -/
structure ScopeExtension
    (smaller larger : Scope) : Prop where
  variables :
    ∀ fvarId, smaller.variables fvarId → larger.variables fvarId
  joins :
    ∀ fvarId arity,
      smaller.joins fvarId arity → larger.joins fvarId arity
  used :
    ∀ fvarId, smaller.used fvarId → larger.used fvarId

namespace ScopeExtension

/-- Lexical-scope extension is transitive. -/
theorem trans
    {first second third : Scope}
    (firstToSecond : ScopeExtension first second)
    (secondToThird : ScopeExtension second third) :
    ScopeExtension first third where
  variables fvarId hin :=
    secondToThird.variables fvarId
      (firstToSecond.variables fvarId hin)
  joins fvarId arity hin :=
    secondToThird.joins fvarId arity
      (firstToSecond.joins fvarId arity hin)
  used fvarId hin :=
    secondToThird.used fvarId
      (firstToSecond.used fvarId hin)

/-- Adding one local variable extends the lexical scope. -/
theorem addVariable (scope : Scope) (fvarId : FVarId) :
    ScopeExtension scope (scope.addVariable fvarId) where
  variables _ hin := Or.inr hin
  joins _ _ hin := hin
  used _ hin := Or.inr hin

/-- Adding one join declaration extends the lexical scope. -/
theorem addJoin
    (scope : Scope) (fvarId : FVarId) (arity : Nat) :
    ScopeExtension scope (scope.addJoin fvarId arity) where
  variables _ hin := hin
  joins _ _ hin := Or.inr hin
  used _ hin := Or.inr hin

end ScopeExtension

/--
Every variable admitted by a lexical scope is recorded by its used-name
predicate.
-/
def VariableNamesAccounted (scope : Scope) : Prop :=
  ∀ fvarId, scope.variables fvarId → scope.used fvarId

namespace VariableNamesAccounted

/-- The empty lexical scope has no variables. -/
theorem empty :
    VariableNamesAccounted Scope.empty := by
  intro fvarId hvariable
  exact hvariable.elim

/-- Adding a variable records its name and preserves all older names. -/
theorem addVariable
    {scope : Scope}
    (accounted : VariableNamesAccounted scope)
    (fvarId : FVarId) :
    VariableNamesAccounted
      (scope.addVariable fvarId) := by
  intro candidateId hvariable
  change candidateId = fvarId ∨ scope.variables candidateId at hvariable
  change candidateId = fvarId ∨ scope.used candidateId
  exact hvariable.imp_right (accounted candidateId)

/-- Adding a join preserves variable-name accounting. -/
theorem addJoin
    {scope : Scope}
    (accounted : VariableNamesAccounted scope)
    (fvarId : FVarId)
    (arity : Nat) :
    VariableNamesAccounted
      (scope.addJoin fvarId arity) := by
  intro candidateId hvariable
  exact Or.inr (accounted candidateId hvariable)

end VariableNamesAccounted

/--
A generated-local read boundary restricted to the variables admitted by one
lexical scope.
-/
abbrev ScopedJumpCapturedReadBoundary
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext)
    (directContext : Direct.Context)
    (scope : Scope)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (sourceState : rt.State) : Type :=
  ScopedReads scope rt.read
    (CapturedLocalRead refinement directContext loweringState targetLocals targetTemps memory)
    sourceState

namespace ScopedReads

/--
Transport scoped captured reads across lowering that preserves every existing local binding.
-/
def rebaseLoweringStatePreserving
    {Source State : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {scope : Scope}
    {lookup : State → FVarId → Option Source}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {sourceState : State}
    (preserves :
      ∀ {name binding},
        ToClight.findLocal? name initialLoweringState.locals =
            some binding →
          ToClight.findLocal? name finalLoweringState.locals =
            some binding)
    (reads :
      ScopedReads scope lookup
        (CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
          targetLocals targetTemps memory)
        sourceState) :
    ScopedReads scope lookup
      (CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
        targetLocals targetTemps memory)
      sourceState where
  capture inScope sourceRead :=
    CapturedLocalReadWith.rebaseLoweringStatePreserving preserves
      (reads.capture inScope sourceRead)

/--
Relocate scoped captured reads when the selected generated entry resolves exactly the binding
required by each captured variable.

This pointwise interface is weaker than preserving the complete incoming local stack: a jump may
leave an inner C block while every captured variable keeps its exact binding at the label entry.
-/
def relocateLoweringState
    {Source State : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {scope : Scope}
    {lookup : State → FVarId → Option Source}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {sourceState : State}
    (reads :
      ScopedReads scope lookup
        (CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
          targetLocals targetTemps memory)
        sourceState)
    (resolves :
      ∀ {fvarId : FVarId} {sourceValue : Source}
          (inScope : scope.variables fvarId)
          (sourceRead : lookup sourceState fvarId = some sourceValue),
        let read := reads.capture inScope sourceRead
        ToClight.findLocal? read.sourceName finalLoweringState.locals =
          some read.sourceBinding) :
    ScopedReads scope lookup
      (CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
        targetLocals targetTemps memory)
      sourceState where
  capture inScope sourceRead :=
    let read := reads.capture inScope sourceRead
    CapturedLocalReadWith.relocateLoweringState read (resolves inScope sourceRead)

/-- Transport scoped captured reads across an unchanged generated-local list. -/
def rebaseLoweringState
    {Source State : Type}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {ValueRelation : Source → model.Value → Prop}
    {directContext : Direct.Context}
    {scope : Scope}
    {lookup : State → FVarId → Option Source}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory : model.Memory}
    {sourceState : State}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (reads :
      ScopedReads scope lookup
        (CapturedLocalReadWith clightContext ValueRelation directContext initialLoweringState
          targetLocals targetTemps memory)
        sourceState) :
    ScopedReads scope lookup
      (CapturedLocalReadWith clightContext ValueRelation directContext finalLoweringState
        targetLocals targetTemps memory)
      sourceState where
  capture inScope sourceRead :=
    CapturedLocalReadWith.rebaseLoweringState localsEqual
      (reads.capture inScope sourceRead)

end ScopedReads

namespace ScopedJumpCapturedReadBoundary

/--
The `lean_box(0)` call preserves every read admitted by the
current lexical scope.
-/
noncomputable def preservedByBoxErased
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps targetTemps' :
      ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {sourceState : Runtime.State}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {external : Clight.ExternalFunction}
    {zeroValue resultValue : model.Value}
    {trace : model.Trace}
    (externalName :
      NamedExternal clightContext "lean_box" external)
    (externalCall :
      model.externalCall external [zeroValue] memory
        trace resultValue memory')
    (reads :
      ScopedJumpCapturedReadBoundary refinement directContext scope
        loweringState targetLocals targetTemps memory sourceState) :
    ScopedJumpCapturedReadBoundary refinement directContext scope
      loweringState targetLocals targetTemps' memory' sourceState where
  capture inScope sourceRead :=
    CapturedLocalRead.preservedByBoxErased
      boundary externalName externalCall
      (reads.capture inScope sourceRead)

/--
One exact generated parameter assignment preserves the captured lexical
locals and adds the newly bound parameter to the readable scope.
-/
noncomputable def afterParameterAssignment
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {sourceState : Runtime.State}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    (reads :
      ScopedJumpCapturedReadBoundary refinement directContext scope
        loweringState targetLocals targetTemps memory sourceState)
    (assignment :
      JumpParameterAssignment refinement directContext
        loweringState targetLocals targetTemps sourceState memory memory'
        parameter sourceValue) :
    ScopedJumpCapturedReadBoundary refinement directContext
      (scope.addParam parameter) loweringState targetLocals targetTemps
      memory' (sourceState.write parameter.fvarId sourceValue) where
  capture := by
    intro argumentId argumentValue inScope argumentRead
    change Runtime.Value at argumentValue
    change
      argumentId = parameter.fvarId ∨
        scope.variables argumentId
      at inScope
    by_cases identifier_eq : argumentId = parameter.fvarId
    · subst argumentId
      change
        (sourceState.write parameter.fvarId sourceValue).read
            parameter.fvarId =
          some argumentValue at argumentRead
      have sourceValue_eq : sourceValue = argumentValue := by
        exact Option.some.inj (by
          simpa [Runtime.State.write, Runtime.State.read] using argumentRead)
      subst argumentValue
      exact
        CapturedLocalRead.ofParameterAssignment assignment
    · have previouslyInScope :
          scope.variables argumentId :=
        inScope.resolve_left identifier_eq
      have identifier_ne :
          argumentId ≠ parameter.fvarId :=
        identifier_eq
      have name_ne :
          argumentId.name ≠ parameter.fvarId.name := by
        intro name_eq
        apply identifier_ne
        cases argumentId
        cases parameter.fvarId
        simp_all
      have priorRead :
          sourceState.read argumentId = some argumentValue := by
        change
          (sourceState.write parameter.fvarId sourceValue).read argumentId =
            some argumentValue at argumentRead
        rw [Runtime.State.read_write_of_name_ne
          sourceState parameter.fvarId argumentId sourceValue name_ne]
          at argumentRead
        exact argumentRead
      let read := reads.capture previouslyInScope priorRead
      have emittedNamesDistinct :
          assignment.destinationName ≠ read.sourceName :=
        assignment.localNamesInjective assignment.parameterLocalEmission
          read.argumentEmission (Ne.symm identifier_ne)
      exact
        CapturedLocalRead.preservedByDistinctAssignment
          read boundary emittedNamesDistinct
          assignment.loweringIdentifiers
          assignment.generatedLocal.resolves
          assignment.localBlocksInjective assignment.localLookup
          assignment.assignment

end ScopedJumpCapturedReadBoundary

end CertiLean.EmitC.Simulation
