/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.SelfTail.Buffered

import all CertiLean.Simulation.Concrete.SelfTail.Buffered

/-!
# Concrete buffered self tail calls: the declaration pass

A buffered self tail call first declares one temporary `_tmp_<index>` per changed argument. This
module executes all these declarations, for every program:

* `BufferedArguments`: the facts the declaration pass needs of each changed indexed triple: its
  argument is a captured local of the parameter's emitted type, in scope and read by the source
  state, and the temporary's checked identifier is listed among the function's variables;
* `AllocationBufferedDeclarations` and `bufferedDeclarations`: the emitted declarations execute as
  the checked statement steps of the declaration pass, keep the source state, the state relation
  and every lexical read, and leave every temporary readable with its argument's value
  (`BufferedTemporaries`), ready for the copy pass (`bufferedCopies`).
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
The facts the declaration pass of a buffered self tail call needs of its indexed triples
`entries`, with the source values `values` of the changed ones: a triple whose argument is the
parameter itself needs nothing; every other one has a captured local argument in `scope`, read by
`sourceState`, of the parameter's emitted type, and the checked identifier of its temporary is
listed among the variables of `function` at the parameter's Clight type.
-/
inductive BufferedArguments
    (directContext : Direct.Context)
    (function : Clight.Function)
    (scope : Scope)
    (sourceState : Runtime.State) :
    List ConstructorCorrespondence.IndexedTailCallTriple → List Runtime.Value → Prop where
  | nil : BufferedArguments directContext function scope sourceState [] []
  | same
      {parameter : Param .impure} {argument : Arg .impure} {surfaceArgument : Surface.Expr}
      {index : Nat} {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
      {values : List Runtime.Value}
      (hsame : Direct.parameterEqualsArgument parameter argument = true)
      (tail : BufferedArguments directContext function scope sourceState entries values) :
      BufferedArguments directContext function scope sourceState
        ((((parameter, argument), surfaceArgument), index) :: entries) values
  | changed
      {parameter : Param .impure} {argumentId : FVarId} {surfaceArgument : Surface.Expr}
      {index : Nat} {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
      {value : Runtime.Value} {values : List Runtime.Value} {surfaceType : Surface.CType}
      {identifier : Clight.Ident} {clightType : Clight.CType}
      (hsame : Direct.parameterEqualsArgument parameter (.fvar argumentId) = false)
      (emission : directContext.local argumentId = .ok surfaceArgument)
      (inScope : scope.variables argumentId)
      (sourceRead : sourceState.read argumentId = some value)
      (types : Readiness.JumpCapturedTypeReadiness directContext parameter argumentId)
      (typeEmission : Direct.ofImpureType parameter.type = .ok surfaceType)
      (htype : ToClight.ofType LP64ClightContext.context surfaceType = .ok clightType)
      (hidentifier :
        LP64ClightContext.context.identifier ("_tmp_" ++ toString index) = some identifier)
      (member : (identifier, clightType) ∈ function.variables)
      (tail : BufferedArguments directContext function scope sourceState entries values) :
      BufferedArguments directContext function scope sourceState
        ((((parameter, .fvar argumentId), surfaceArgument), index) :: entries) (value :: values)

/--
The declarations of a buffered self tail call for the indexed triples `entries`: the emitted
declarations as checked statement steps from `loweringState` to `finalLoweringState`, which keep
the local and temporary environments, the temporaries they make readable with the saved values
`values`, the state relation and the reads of `scope` at the unchanged source state, the local
entry invariant at the final lowering state, the preservation of every resolved local and of
every set of valid blocks disjoint from the local blocks, and the transport of the read of any
other temporary.
-/
structure AllocationBufferedDeclarations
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
    (sourceState : Runtime.State)
    (initialMemory : Memory.State)
    (entries : List ConstructorCorrespondence.IndexedTailCallTriple)
    (values : List Runtime.Value) : Type where
  declarations : List Surface.Statement
  finalLoweringState : ToClight.State
  finalMemory : Memory.State
  statements :
    SemanticBridge.FilterMapGeneratedStatementResources (clightModel program runtime)
      LP64ClightContext.context ConstructorCorrespondence.emitTailDeclaration entries
      loweringState finalLoweringState targetLocals targetLocals targetTemps targetTemps
      initialMemory finalMemory declarations
  temporaries :
    BufferedTemporaries program runtime finalLoweringState targetLocals targetTemps allocation
      finalMemory entries values
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites targetLocals
      allocation sourceState finalMemory
  finalReads :
    ScopedCapturedReadBoundary program runtime directContext scope finalLoweringState
      targetLocals targetTemps allocation finalMemory sourceState
  finalLocalEntry :
    JumpLocalEntry (clightModel program runtime) LP64ClightContext.context directContext
      function finalLoweringState targetLocals
  preservesLocals :
    ∀ {name : String} {binding : ToClight.LocalBinding},
      ToClight.findLocal? name loweringState.locals = some binding →
        ToClight.findLocal? name finalLoweringState.locals = some binding
  reservedPreservation :
    ∀ {reserved : Block → Prop} {earlier : Memory.State},
      (∀ block, reserved block → earlier.validBlock block) →
      (∀ {identifier block type},
        targetLocals identifier = some (block, type) → ¬ reserved block) →
      earlier.PreservesReservedBlocks reserved initialMemory →
      earlier.PreservesReservedBlocks reserved finalMemory
  transport :
    ∀ {index : Nat} {surfaceType : Surface.CType} {value : Runtime.Value},
      (∀ entry ∈ entries, entry.2 ≠ index) →
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals targetTemps
          allocation initialMemory index surfaceType value →
        AllocationBufferedTemporaryRead program runtime finalLoweringState targetLocals
          targetTemps allocation finalMemory index surfaceType value

/--
A declaration of another temporary keeps the read of a temporary: the declared temporary has
another name, hence another identifier and another stack block.
-/
@[no_expose] noncomputable def AllocationBufferedDeclaration.afterTemporary
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {scope : Scope}
    {loweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {memory finalMemory : Memory.State}
    {index otherIndex : Nat}
    {surfaceType otherSurfaceType : Surface.CType}
    {surfaceArgument : Surface.Expr}
    {sourceValue otherValue : Runtime.Value}
    (declaration :
      AllocationBufferedDeclaration program runtime projectionIds directContext function
        scope loweringState finalLoweringState targetLocals targetTemps allocation
        sourceState memory finalMemory index surfaceType surfaceArgument sourceValue)
    (localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        directContext function loweringState targetLocals)
    (indices_ne : otherIndex ≠ index)
    (other :
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals targetTemps
        allocation memory otherIndex otherSurfaceType otherValue) :
    AllocationBufferedTemporaryRead program runtime finalLoweringState targetLocals
      targetTemps allocation finalMemory otherIndex otherSurfaceType otherValue :=
  have different : declaration.temporary.readBlock ≠ other.readBlock := by
    intro blocks_eq
    have identifiers_ne :
        declaration.temporary.generatedLocal.binding.identifier ≠
          other.generatedLocal.binding.identifier :=
      ToClight.Context.SourceIdentifiersInjective.identifiers_ne
        LP64ClightContext.sourceIdentifiersInjective
        (tailTemporaryName_ne (Ne.symm indices_ne))
        (declaration.finalLocalEntry.loweringIdentifiers
          declaration.temporary.generatedLocal.resolves)
        (localEntry.loweringIdentifiers other.generatedLocal.resolves)
    exact identifiers_ne
      (localEntry.localBlocksInjective declaration.temporary.localLookup other.localLookup
        blocks_eq)
  (other.rebaseLoweringState declaration.preservesLocals).ofDistinctBlockAssignment different
    declaration.assignment.choose_spec.choose_spec

/--
**The declarations of a buffered self tail call**, for every program: from the facts
`BufferedArguments` of the indexed triples `entries`, the state relation, the reads of `scope`
and the local entry invariant, with the temporary name of every changed entry of `entries`
still unbound and the indices distinct, the emitted declarations execute as checked statement
steps to a state where every temporary reads its argument's value, at the unchanged source state.
-/
theorem bufferedDeclarations
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {scope : Scope}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    (sourceTyped : SourceStateTyped directContext sourceState) :
    ∀ {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
      {values : List Runtime.Value},
      BufferedArguments directContext function scope sourceState entries values →
      ∀ {loweringState : ToClight.State} {memory : Memory.State},
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
          allocation sourceState memory →
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
          targetLocals targetTemps allocation memory sourceState →
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
          directContext function loweringState targetLocals →
      (∀ entry ∈ entries,
        Direct.parameterEqualsArgument entry.1.1.1 entry.1.1.2 = false →
          ToClight.findLocal? ("_tmp_" ++ toString entry.2) loweringState.locals = none) →
      (entries.map Prod.snd).Nodup →
      Nonempty
        (AllocationBufferedDeclarations program runtime projectionIds directContext function
          scope loweringState targetLocals targetTemps allocation sourceState memory entries
          values) := by
  intro entries values arguments
  induction arguments with
  | nil =>
      intro loweringState memory relation reads localEntry _ _
      exact ⟨{
        declarations := []
        finalLoweringState := loweringState
        finalMemory := memory
        statements := .nil loweringState targetLocals targetTemps memory
        temporaries := .nil
        finalRelation := relation
        finalReads := reads
        finalLocalEntry := localEntry
        preservesLocals := fun lookup => lookup
        reservedPreservation := fun _ _ frame => frame
        transport := fun _ temporary => temporary }⟩
  | same hsame _ induction =>
      intro loweringState memory relation reads localEntry fresh distinct
      simp only [List.map_cons, List.nodup_cons] at distinct
      rcases induction relation reads localEntry
          (fun entry member => fresh entry (List.mem_cons_of_mem _ member)) distinct.2 with
        ⟨result⟩
      exact ⟨{
        declarations := result.declarations
        finalLoweringState := result.finalLoweringState
        finalMemory := result.finalMemory
        statements :=
          .skip (ConstructorCorrespondence.emitTailDeclaration_same hsame) result.statements
        temporaries := .same hsame result.temporaries
        finalRelation := result.finalRelation
        finalReads := result.finalReads
        finalLocalEntry := result.finalLocalEntry
        preservesLocals := result.preservesLocals
        reservedPreservation := result.reservedPreservation
        transport := fun notMember temporary =>
          result.transport
            (fun entry member => notMember entry (List.mem_cons_of_mem _ member)) temporary }⟩
  | @changed parameter argumentId surfaceArgument index entries value values surfaceType
      identifier clightType hsame emission inScope sourceRead types typeEmission htype
      hidentifier member _ induction =>
      intro loweringState memory relation reads localEntry fresh distinct
      simp only [List.map_cons, List.nodup_cons] at distinct
      have read := reads.capture inScope sourceRead
      have surface_eq : surfaceArgument = .local read.sourceName read.sourceSurfaceType :=
        Except.ok.inj (emission.symm.trans read.argumentEmission)
      subst surface_eq
      have notMember : ∀ entry ∈ entries, entry.2 ≠ index := fun entry member same =>
        distinct.1 (List.mem_map.mpr ⟨entry, member, same⟩)
      obtain ⟨_, _, ⟨declaration⟩⟩ :=
        read.bufferedTemporary sourceRead sourceTyped relation reads localEntry types
          typeEmission htype hidentifier (fresh _ List.mem_cons_self hsame) member
      rcases induction declaration.finalRelation declaration.finalReads
          declaration.finalLocalEntry
          (fun entry member changed =>
            declaration.absentPreserved (tailTemporaryName_ne (notMember entry member))
              (fresh entry (List.mem_cons_of_mem _ member) changed))
          distinct.2 with
        ⟨result⟩
      obtain ⟨_, _, assignment⟩ := declaration.assignment
      exact ⟨{
        declarations := _ :: result.declarations
        finalLoweringState := result.finalLoweringState
        finalMemory := result.finalMemory
        statements :=
          .statement
            (ConstructorCorrespondence.emitTailDeclaration_changed hsame typeEmission)
            declaration.step result.statements
        temporaries :=
          .changed hsame typeEmission (result.transport notMember declaration.temporary)
            result.temporaries
        finalRelation := result.finalRelation
        finalReads := result.finalReads
        finalLocalEntry := result.finalLocalEntry
        preservesLocals := fun lookup =>
          result.preservesLocals (declaration.preservesLocals lookup)
        reservedPreservation := fun valid unreserved frame =>
          result.reservedPreservation valid unreserved <|
            frame.assignLocation (unreserved declaration.temporary.localLookup)
              (by simpa [clightModel, Memory.assign] using assignment)
        transport := fun notMemberHere temporary =>
          result.transport
            (fun entry member => notMemberHere entry (List.mem_cons_of_mem _ member))
            (declaration.afterTemporary localEntry
              (fun same => notMemberHere _ List.mem_cons_self same.symm) temporary) }⟩

end CertiLean.CompCert.V318.Concrete.Runtime
