/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.SelfTail.BufferedPass
import CertiLean.Simulation.Concrete.SelfTail.Let

/-!
# Concrete buffered self tail calls: the frame after the assignments

The two passes of a buffered self tail call, the declarations of the temporaries
(`bufferedDeclarations`) and the copies into the parameters (`bufferedCopies`), joined for every
program:

* `AllocationJumpDestination.rebaseLoweringStatePreserving`: a destination stays a destination
  across a lowering step that keeps every local binding;
* `BufferedArguments.boundTyped`: binding the copied parameters to the saved values keeps the
  typing of the source state;
* `AllocationBufferedAssignments` and `bufferedAssignments`: both passes execute as checked
  statement steps and end in the target frame after the assignments (`SelfTailAssigned`), the
  frame that the restart at `_start` reads;
* `AllocationBufferedAssignments.toPrefixResources`: the two passes as the resources of the
  emitted buffered block;
* `BufferedArguments.ofPairs`: the facts `BufferedArguments` from the call site: the emitted
  arguments, their scope, the destinations, the type readiness and the source values of the
  changed pairs, and the variables of the function.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/-- A lowering step that keeps every local binding keeps a jump destination. -/
def AllocationJumpDestination.rebaseLoweringStatePreserving
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {parameter : Param .impure}
    (preserves :
      ∀ {name : String} {binding : ToClight.LocalBinding},
        ToClight.findLocal? name initialLoweringState.locals = some binding →
          ToClight.findLocal? name finalLoweringState.locals = some binding)
    (destination :
      AllocationJumpDestination directContext function initialLoweringState parameter) :
    AllocationJumpDestination directContext function finalLoweringState parameter where
  toJoinParameterLocal := destination.toJoinParameterLocal.rebaseLoweringState preserves
  functionMember := destination.functionMember

/--
Binding the copied parameters of the indexed triples `entries` to the saved values keeps the
typing of any typed source state: each saved value is the value of a typed argument of the
parameter's emitted type, and each parameter has a generated destination.
-/
theorem BufferedArguments.boundTyped
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {scope : Scope}
    {sourceState : Runtime.State}
    {loweringState : ToClight.State}
    (sourceTyped : SourceStateTyped directContext sourceState) :
    ∀ {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
      {values : List Runtime.Value},
      BufferedArguments directContext function scope sourceState entries values →
      (∀ entry ∈ entries,
        Nonempty
          (AllocationJumpDestination directContext function loweringState entry.1.1.1)) →
      ∀ {state boundState : Runtime.State},
        SourceStateTyped directContext state →
        bindParams (Runtime.model primitives) (bufferedParameters entries) values state =
          some boundState →
        SourceStateTyped directContext boundState := by
  intro entries values arguments
  induction arguments with
  | nil =>
      intro _ state boundState typed binding
      simp only [bufferedParameters, bindParams] at binding
      cases binding
      exact typed
  | same hsame _ induction =>
      intro destinations state boundState typed binding
      simp only [bufferedParameters, hsame, ite_true] at binding
      exact induction
        (fun entry member => destinations entry (List.mem_cons_of_mem _ member)) typed binding
  | @changed parameter _ _ _ _ value _ _ _ _ hsame _ _ sourceRead types _ _ _ _ _ induction =>
      intro destinations state boundState typed binding
      simp only [bufferedParameters, hsame, Bool.false_eq_true, ite_false, bindParams]
        at binding
      rcases destinations _ List.mem_cons_self with ⟨destination⟩
      cases types with
      | intro sourceType surfaceType sourceTypeLookup sourceTypeEmission
          parameterTypeEmission =>
          have nextTyped :
              SourceStateTyped directContext
                ((Runtime.model primitives).write state parameter.fvarId value) := by
            intro localId localValue read
            exact
              (typed.writeEmitted destination.parameterLocalEmission
                (sourceTypeEmission.trans
                  (parameterTypeEmission.symm.trans
                    (Direct.parameterExpression_type destination.parameterEmission)))
                (sourceTyped.generatedAt sourceRead sourceTypeLookup)) read
          intro localId localValue read
          exact induction
            (fun entry member => destinations entry (List.mem_cons_of_mem _ member))
            nextTyped binding read

/--
The two passes of a buffered self tail call for the indexed triples `entries`, at the source
state `boundState` that binds the copied parameters: the emitted declarations and copies as
checked statement steps, which keep the local and temporary environments, through the lowering
state `declarationLoweringState` after the declarations, and the target frame after the
assignments, whose temporaries are `targetTemps` and whose memory is the memory after the
copies.
-/
structure AllocationBufferedAssignments
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (scope : Scope)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (boundState : Runtime.State)
    (initialMemory : Memory.State)
    (entries : List ConstructorCorrespondence.IndexedTailCallTriple) : Type where
  declarations : List Surface.Statement
  copies : List Surface.Statement
  declarationLoweringState : ToClight.State
  declarationMemory : Memory.State
  finalMemory : Memory.State
  declarationStatements :
    SemanticBridge.FilterMapGeneratedStatementResources (clightModel program runtime)
      LP64ClightContext.context ConstructorCorrespondence.emitTailDeclaration entries
      loweringState declarationLoweringState targetLocals targetLocals targetTemps targetTemps
      initialMemory declarationMemory declarations
  copyStatements :
    SemanticBridge.FilterMapGeneratedStatementResources (clightModel program runtime)
      LP64ClightContext.context ConstructorCorrespondence.emitTailCopy entries
      declarationLoweringState declarationLoweringState targetLocals targetLocals targetTemps
      targetTemps declarationMemory finalMemory copies
  assigned :
    SelfTailAssigned (scope := scope) program runtime projectionIds directContext function
      (bufferedParameters entries) boundState targetLocals allocation initialMemory
  finalTemps_eq : assigned.finalTemps = targetTemps
  finalMemory_eq : assigned.finalMemory = finalMemory

/--
**The assignments of a buffered self tail call**, for every program: from the facts
`BufferedArguments` of the indexed triples `entries`, a generated destination for each of their
parameters, the binding of the copied parameters to the saved values, the state relation, the
reads of `scope`, the local entry invariant, unbound temporary names of the changed entries and
distinct indices, the emitted declarations and copies execute as checked statement steps to the
target frame after the assignments at the bound source state.
-/
theorem bufferedAssignments
    (primitives : Runtime.Primitives)
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState boundState : Runtime.State}
    {memory : Memory.State}
    {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
    {values : List Runtime.Value}
    (sourceTyped : SourceStateTyped directContext sourceState)
    (arguments : BufferedArguments directContext function scope sourceState entries values)
    (destinations :
      ∀ entry ∈ entries,
        Nonempty
          (AllocationJumpDestination directContext function loweringState entry.1.1.1))
    (binding :
      bindParams (Runtime.model primitives) (bufferedParameters entries) values sourceState =
        some boundState)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation sourceState memory)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
        targetLocals targetTemps allocation memory sourceState)
    (localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        directContext function loweringState targetLocals)
    (fresh :
      ∀ entry ∈ entries,
        Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false →
          ToClight.findLocal? ("_tmp_" ++ toString entry.2) loweringState.locals = none)
    (distinct : (entries.map Prod.snd).Nodup) :
    Nonempty
      (AllocationBufferedAssignments program runtime projectionIds directContext function
        scope loweringState targetLocals targetTemps allocation boundState memory entries) := by
  rcases bufferedDeclarations sourceTyped arguments relation reads localEntry fresh distinct with
    ⟨declarations⟩
  rcases bufferedCopies primitives declarations.finalLocalEntry declarations.temporaries
      (fun entry member =>
        let ⟨destination⟩ := destinations entry member
        ⟨destination.rebaseLoweringStatePreserving declarations.preservesLocals⟩)
      binding declarations.finalRelation declarations.finalReads with
    ⟨copies⟩
  exact ⟨{
    declarations := declarations.declarations
    copies := copies.copies
    declarationLoweringState := declarations.finalLoweringState
    declarationMemory := declarations.finalMemory
    finalMemory := copies.finalMemory
    declarationStatements := declarations.statements
    copyStatements := copies.statements
    assigned := {
      finalLoweringState := declarations.finalLoweringState
      finalTemps := targetTemps
      finalAllocation := allocation
      finalMemory := copies.finalMemory
      allocationExtension := BlockAllocation.Extends.refl _
      finalRelation := copies.finalRelation
      finalTyped := arguments.boundTyped sourceTyped destinations sourceTyped binding
      finalReads := copies.finalReads
      finalLocalEntry := declarations.finalLocalEntry
      reservedPreservation := fun valid unreserved frame =>
        copies.reservedPreservation valid unreserved
          (declarations.reservedPreservation valid unreserved frame) }
    finalTemps_eq := rfl
    finalMemory_eq := rfl }⟩

/--
The two passes of a buffered self tail call over the indexed triples `triples.zipIdx`, as the
resources of the emitted block `{ declarations; copies }`: the lowering state after the block
is the one after the declarations with the locals before the block.
-/
def AllocationBufferedAssignments.toPrefixResources
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {scope : Scope}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {boundState : Runtime.State}
    {memory : Memory.State}
    {parameters : List (Param .impure)}
    {arguments : List (Arg .impure)}
    {triples : List ConstructorCorrespondence.TailCallTriple}
    {assignments : List Surface.Statement}
    (resources :
      AllocationBufferedAssignments program runtime projectionIds directContext function
        scope loweringState targetLocals targetTemps allocation boundState memory
        triples.zipIdx)
    (hoverwrite : Direct.overwritesLaterParameter parameters arguments = true)
    (nonempty : resources.declarations ++ resources.copies ≠ []) :
    SemanticBridge.FilteredTailCallPrefixExecutionResources (clightModel program runtime)
      LP64ClightContext.context (assignments := assignments)
      [.block (resources.declarations ++ resources.copies)]
      (.buffered resources.declarations resources.copies hoverwrite
        resources.declarationStatements.emission resources.copyStatements.emission)
      loweringState
      { resources.declarationLoweringState with locals := loweringState.locals }
      targetLocals targetLocals targetTemps targetTemps memory resources.finalMemory :=
  .buffered resources.declarations resources.copies hoverwrite
    resources.declarationStatements resources.copyStatements nonempty

/--
**The argument facts of a buffered self tail call from its call site**, for every program: for
the parameter and argument pairs `pairs`, with the emitted arguments `surfaceArguments`, every
argument in `scope`, a generated destination for every parameter, no erased argument among the
changed pairs, the type readiness and the source values `values` of the changed pairs, and the
temporary of every changed pair listed among the variables of `function` at its destination's
Clight type, the indexed triples from `start` satisfy `BufferedArguments`.
-/
theorem BufferedArguments.ofPairs
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {scope : Scope}
    {sourceState : Runtime.State}
    {loweringState : ToClight.State} :
    ∀ {pairs : List (Param .impure × Arg .impure)} {surfaceArguments : List Surface.Expr}
      {values : List Runtime.Value} {start : Nat},
      (pairs.map Prod.snd).mapM (Direct.emitArg directContext) = .ok surfaceArguments →
      (∀ pair ∈ pairs, ArgReady scope pair.2) →
      (∀ pair ∈ pairs,
        Nonempty (AllocationJumpDestination directContext function loweringState pair.1)) →
      (∀ pair ∈ pairs,
        Direct.parameterEqualsArgument pair.1 pair.2 = false → pair.2 ≠ .erased) →
      Readiness.JumpArgumentTypesReady directContext
          ((pairs.filter fun pair => !Direct.parameterEqualsArgument pair.1 pair.2).map
            Prod.fst)
          ((pairs.filter fun pair => !Direct.parameterEqualsArgument pair.1 pair.2).map
            Prod.snd) →
      EvalArgs (Runtime.model primitives) sourceState
          ((pairs.filter fun pair => !Direct.parameterEqualsArgument pair.1 pair.2).map
            Prod.snd)
          values →
      (∀ entry ∈
          (((pairs.map Prod.fst).zip (pairs.map Prod.snd)).zip surfaceArguments).zipIdx start,
        Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false →
        ∀ destination :
          AllocationJumpDestination directContext function loweringState entry.1.1.1,
          (LP64ClightContext.sourceIdentifier ("_tmp_" ++ toString entry.2),
              destination.generatedLocal.binding.type) ∈ function.variables) →
      BufferedArguments directContext function scope sourceState
        ((((pairs.map Prod.fst).zip (pairs.map Prod.snd)).zip surfaceArguments).zipIdx start)
        values := by
  intro pairs
  induction pairs with
  | nil =>
      intro surfaceArguments values start emission _ _ _ _ evaluated _
      obtain rfl : surfaceArguments = [] := by
        simpa [pure, Except.pure] using emission.symm
      simp only [List.filter_nil, List.map_nil] at evaluated
      match values, evaluated with
      | [], .nil => exact .nil
  | cons pair pairs induction =>
      obtain ⟨parameter, argument⟩ := pair
      intro surfaceArguments values start emission ready destinations notErased types
        evaluated members
      cases headEmission : Direct.emitArg directContext argument with
      | error error =>
          simp [List.mapM_cons, headEmission, bind, Except.bind] at emission
      | ok surfaceArgument =>
          cases tailEmission : (pairs.map Prod.snd).mapM (Direct.emitArg directContext) with
          | error error =>
              simp [List.mapM_cons, headEmission, tailEmission, bind, Except.bind] at emission
          | ok surfaceTail =>
              obtain rfl : surfaceArguments = surfaceArgument :: surfaceTail := by
                simpa [List.mapM_cons, headEmission, tailEmission, bind, Except.bind, pure,
                  Except.pure] using emission.symm
              have readyTail : ∀ pair ∈ pairs, ArgReady scope pair.2 :=
                fun pair member => ready pair (List.mem_cons_of_mem _ member)
              have destinationsTail :
                  ∀ pair ∈ pairs,
                    Nonempty
                      (AllocationJumpDestination directContext function loweringState
                        pair.1) :=
                fun pair member => destinations pair (List.mem_cons_of_mem _ member)
              have notErasedTail :
                  ∀ pair ∈ pairs,
                    Direct.parameterEqualsArgument pair.1 pair.2 = false →
                      pair.2 ≠ .erased :=
                fun pair member => notErased pair (List.mem_cons_of_mem _ member)
              have membersTail := fun entry member =>
                members entry (List.mem_cons_of_mem _ member)
              simp only [List.map_cons, List.zip_cons_cons, List.zipIdx_cons]
              cases hsame : Direct.parameterEqualsArgument parameter argument with
              | true =>
                  simp only [List.filter_cons, hsame, Bool.not_true, Bool.false_eq_true,
                    ↓reduceIte] at types evaluated
                  exact .same hsame
                    (induction tailEmission readyTail destinationsTail notErasedTail types
                      evaluated membersTail)
              | false =>
                  simp only [List.filter_cons, hsame, Bool.not_false, ↓reduceIte,
                    List.map_cons] at types evaluated
                  cases argument with
                  | erased => exact absurd rfl (notErased _ List.mem_cons_self hsame)
                  | fvar argumentId =>
                      cases types with
                      | fvar sourceType surfaceType sourceTypeLookup sourceTypeEmission
                          parameterTypeEmission typesTail =>
                          match values, evaluated with
                          | _ :: _, .cons (.fvar sourceRead) evaluatedTail =>
                              rcases destinations _ List.mem_cons_self with ⟨destination⟩
                              have surfaceType_eq :
                                  destination.destinationSurfaceType = surfaceType := by
                                have emitted :=
                                  Direct.parameterExpression_type
                                    destination.parameterEmission
                                rw [parameterTypeEmission] at emitted
                                exact (Except.ok.inj emitted).symm
                              exact .changed hsame headEmission (ready _ List.mem_cons_self)
                                sourceRead
                                (.intro sourceType surfaceType sourceTypeLookup
                                  sourceTypeEmission parameterTypeEmission)
                                parameterTypeEmission
                                (surfaceType_eq ▸ destination.generatedLocal.typeTranslation)
                                rfl
                                (members _ List.mem_cons_self hsame destination)
                                (induction tailEmission readyTail destinationsTail
                                  notErasedTail typesTail evaluatedTail membersTail)
                  | _ => cases types

end CertiLean.CompCert.V318.Concrete.Runtime
