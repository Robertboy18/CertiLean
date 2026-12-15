/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Jump.Args

/-!
# Concrete buffered self tail calls: the temporaries

When a direct parameter copy of a self tail call would overwrite a parameter that a later
argument still reads, the emitter first declares one temporary `_tmp_<index>` per changed
argument, initialized by that argument, and then copies the temporaries into the parameters.
This module gives the concrete execution of one such declaration and of one such copy, for
every program:

* `Runtime.State.write_of_read`: writing the value a free variable already reads leaves the
  source state unchanged;
* `ToClight.lower_local_declaration`: the checked lowering of a declaration initialized by a
  local read is one store of that local into the declared stack variable;
  `ToClight.lower_local_declaration_run`: for a fresh declared name that lowering succeeds;
* `AllocationBufferedTemporaryRead`: the concrete read of one temporary, with its value
  related to the source value of the argument it saved;
* `AllocationCapturedLocalRead.bufferedDeclaration`: the declaration of a temporary from a
  captured argument read, as a checked statement step that keeps the source state, the state
  relation and every lexical read, and makes the temporary readable;
  `AllocationCapturedLocalRead.bufferedTemporary`: that step exists for a fresh temporary listed
  among the function's variables and an argument of the parameter's emitted type;
* `AllocationBufferedTemporaryRead.ofDistinctBlockAssignment` and `.rebaseLoweringState`: a
  temporary stays readable across a store into another block and across a lowering step that
  keeps its binding;
* `AllocationBufferedCopy` and `AllocationBufferedTemporaryRead.bufferedCopy`: the copy of a
  temporary into the generated local of its self parameter exists; `AllocationBufferedCopy.step`
  executes it as a checked statement step, `.afterCapturedReads` adds the parameter to the readable
  scope with the saved value, and `.afterTemporary` keeps every other temporary readable;
* `bufferedCopies`: all copies of a buffered self tail call, as the checked statement steps of
  the emitted copy pass (`BufferedTemporaries` gives the temporaries it reads), reach the source
  state that binds the copied parameters (`bufferedParameters`).
-/

namespace CertiLean.Runtime

/-- Writing the value a free variable already reads leaves the state unchanged. -/
theorem State.write_of_read {state : State} {fvarId : Lean.FVarId} {value : Value}
    (read : state.read fvarId = some value) :
    state.write fvarId value = state := by
  cases state with
  | mk locals heap next =>
    simp only [State.write, State.mk.injEq, and_true]
    funext candidate
    split
    · rename_i same
      obtain ⟨candidateName⟩ := candidate
      obtain ⟨name⟩ := fvarId
      simp only at same
      subst same
      exact read.symm
    · rfl

end CertiLean.Runtime

namespace CertiLean.EmitC.ToClight

open CertiLean.EmitC
open CertiLean.CompCert.V318

/--
The checked lowering of an automatic declaration `name` of a non-array type initialized by a
read of the local `sourceName` is one store of the local's value into the declared stack
variable. The declared name was not bound before; the declaration pushes its binding on the local
stack, and every local that resolved before still resolves to the same binding.
-/
theorem lower_local_declaration
    {context : Context}
    {initialState finalState : State}
    {surfaceType completeType sourceSurfaceType : Surface.CType}
    {name sourceName : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {sourceBinding : LocalBinding}
    {statement : Clight.Statement}
    (hdeclarationType :
      declarationType context surfaceType
          (some (.expression (.local sourceName sourceSurfaceType))) =
        .ok (completeType, clightType, .variable))
    (hidentifier : context.identifier name = some identifier)
    (hsource : findLocal? sourceName initialState.locals = some sourceBinding)
    (hlowering :
      (lowerStatement context
        (.declare .automatic surfaceType name
          (some (.expression (.local sourceName sourceSurfaceType))))).run initialState =
        .ok (statement, finalState)) :
    statement =
        .sequence .skip
          (.assign
            (localExpr
              { sourceName := name, identifier := identifier, type := clightType,
                kind := .variable })
            (decayArray (localExpr sourceBinding))) ∧
      findLocal? name initialState.locals = none ∧
      finalState.locals =
        { sourceName := name, identifier := identifier, type := clightType,
          kind := .variable } :: initialState.locals ∧
      ∀ {other : String} {binding : LocalBinding},
        findLocal? other initialState.locals = some binding →
          findLocal? other finalState.locals = some binding := by
  obtain ⟨decomposedType, decomposedClightType, kind, decomposedIdentifier, identifierState,
      addedState, loweredValue, declarationTypeLowering, identifierLowering, addLocalLowering,
      valueLowering, statement_eq⟩ :=
    lower_declaration_expression_decompose hlowering
  rw [hdeclarationType] at declarationTypeLowering
  injection declarationTypeLowering with declarationTriple_eq
  cases declarationTriple_eq
  obtain ⟨decomposedIdentifier_eq, identifierState_eq⟩ :=
    resolveIdentifier_success identifierLowering
  rw [hidentifier] at decomposedIdentifier_eq
  injection decomposedIdentifier_eq with identifier_eq
  subst decomposedIdentifier
  subst identifierState
  have preserved :
      ∀ {other : String} {binding : LocalBinding},
        findLocal? other initialState.locals = some binding →
          findLocal? other addedState.locals = some binding :=
    fun resolved => addDeclaredLocal_preserves_local addLocalLowering resolved
  rw [SemanticBridge.lower_local_expression context addedState sourceBinding sourceName
    sourceSurfaceType (preserved hsource)] at valueLowering
  injection valueLowering with output_eq
  injection output_eq with loweredValue_eq finalState_eq
  subst loweredValue
  subst finalState
  refine ⟨?_, (addDeclaredLocal_success addLocalLowering).1,
    (addDeclaredLocal_success addLocalLowering).2, preserved⟩
  rw [statement_eq]
  rfl

/--
The checked lowering of an automatic declaration of a fresh name `name` of a non-array type,
initialized by a read of the bound local `sourceName`, succeeds: it is one store of the local's
value into the declared stack variable, pushes the declared binding on the local stack and adds
the variable to the automatic-variable list.
-/
theorem lower_local_declaration_run
    {context : Context}
    {initialState : State}
    {surfaceType completeType sourceSurfaceType : Surface.CType}
    {name sourceName : String}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {sourceBinding : LocalBinding}
    (hdeclarationType :
      declarationType context surfaceType
          (some (.expression (.local sourceName sourceSurfaceType))) =
        .ok (completeType, clightType, .variable))
    (hidentifier : context.identifier name = some identifier)
    (hsource : findLocal? sourceName initialState.locals = some sourceBinding)
    (fresh : findLocal? name initialState.locals = none) :
    (lowerStatement context
        (.declare .automatic surfaceType name
          (some (.expression (.local sourceName sourceSurfaceType))))).run initialState =
      .ok (.sequence .skip
          (.assign
            (localExpr
              { sourceName := name, identifier := identifier, type := clightType,
                kind := .variable })
            (decayArray (localExpr sourceBinding))),
        { initialState with
          locals :=
            { sourceName := name, identifier := identifier, type := clightType,
              kind := .variable } :: initialState.locals
          variables := addVariable (identifier, clightType) initialState.variables }) := by
  have hstorage :
      (Surface.StorageClass.automatic != Surface.StorageClass.automatic) = false := by decide
  have hsource' : findLocal? sourceName
      (({ sourceName := name, identifier := identifier, type := clightType, kind := .variable } :
        LocalBinding) :: initialState.locals) = some sourceBinding := by
    have different : name ≠ sourceName := by
      rintro rfl
      rw [fresh] at hsource
      cases hsource
    simp only [findLocal?, different, ↓reduceIte]
    exact hsource
  simp only [lowerStatement, hstorage, Bool.false_eq_true, ↓reduceIte, hdeclarationType,
    resolveIdentifier, hidentifier, addDeclaredLocal, addLocal, fresh, lowerInitializer,
    Bind.bind, Pure.pure, Except.bind, Except.pure, StateT.bind, StateT.lift, StateT.run, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, StateT.pure, getThe, MonadState.get,
    MonadStateOf.get, StateT.get, modify, MonadState.modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Option.isSome_none]
  have value := SemanticBridge.lower_local_expression context
    { initialState with
      locals :=
        { sourceName := name, identifier := identifier, type := clightType,
          kind := .variable } :: initialState.locals
      variables := addVariable (identifier, clightType) initialState.variables }
    sourceBinding sourceName sourceSurfaceType hsource'
  change lowerExpr context _ _ = _ at value
  rw [value]
  rfl

end CertiLean.EmitC.ToClight

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.Simulation

/--
The concrete read of the temporary `_tmp_<index>` of a buffered self tail call: the checked
binding of the temporary, the stack block it names, and a casted value of its type that is
related, in the allocation world, to the source value of the argument the temporary saved.
-/
structure AllocationBufferedTemporaryRead
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (memory : Memory.State)
    (index : Nat)
    (surfaceType : Surface.CType)
    (sourceValue : Runtime.Value) : Type where
  generatedLocal :
    SemanticBridge.GeneratedLocalBindingCertificate LP64ClightContext.context
      loweringState surfaceType ("_tmp_" ++ toString index)
  readBlock : Block
  targetValue : Value
  localLookup :
    targetLocals generatedLocal.binding.identifier =
      some (readBlock, generatedLocal.binding.type)
  valueRelated :
    allocation.ValueRelation sourceValue targetValue
  casted :
    ClightSemantics.CastedValue (clightModel program runtime)
      generatedLocal.binding.type targetValue
  evaluation :
    ClightSemantics.EvalExpr (clightModel program runtime)
      targetLocals targetTemps memory
      (ToClight.decayArray (ToClight.localExpr generatedLocal.binding))
      targetValue

/--
The declaration of one buffered temporary: its checked statement step, which keeps the local
and temporary environments, together with the state after it. The source state is unchanged,
the state relation and the lexical reads of `scope` hold in the final memory, the temporary
reads the saved value, and the generated locals still realize the final lowering state.
-/
structure AllocationBufferedDeclaration
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (scope : Scope)
    (loweringState finalLoweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState : Runtime.State)
    (memory finalMemory : Memory.State)
    (index : Nat)
    (surfaceType : Surface.CType)
    (surfaceArgument : Surface.Expr)
    (sourceValue : Runtime.Value) : Type where
  step :
    SemanticBridge.GeneratedStatementStep (clightModel program runtime)
      LP64ClightContext.context loweringState finalLoweringState
      targetLocals targetLocals targetTemps targetTemps memory finalMemory
      (.declare .automatic surfaceType ("_tmp_" ++ toString index)
        (some (.expression surfaceArgument)))
  temporary :
    AllocationBufferedTemporaryRead program runtime finalLoweringState targetLocals
      targetTemps allocation finalMemory index surfaceType sourceValue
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
  absentPreserved :
    ∀ {name : String},
      name ≠ "_tmp_" ++ toString index →
        ToClight.findLocal? name loweringState.locals = none →
          ToClight.findLocal? name finalLoweringState.locals = none
  assignment :
    ∃ type value,
      Memory.assign program.composites type memory temporary.readBlock
        (clightModel program runtime).zeroOffset (clightModel program runtime).fullBitfield
        value finalMemory

/--
Declaring the buffered temporary `_tmp_<index>` from a captured argument read, for every
program: the checked lowering is one store of the argument's local into the temporary's stack
block, which preserves the state relation without a source write (the argument already reads
its value), keeps every lexical read (the temporary's block differs from every source local's
block), and leaves the temporary readable with the argument's value.
-/
noncomputable def AllocationCapturedLocalRead.bufferedDeclaration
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
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {leanType : Lean.Expr}
    {surfaceType completeType : Surface.CType}
    {index : Nat}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    {statement : Clight.Statement}
    {block : Block}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (sourceRead : sourceState.read argumentId = some sourceValue)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation sourceState memory)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
        targetLocals targetTemps allocation memory sourceState)
    (localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        directContext function loweringState targetLocals)
    (typeEmission : Direct.ofImpureType leanType = .ok surfaceType)
    (hdeclarationType :
      ToClight.declarationType LP64ClightContext.context surfaceType
          (some (.expression (.local read.sourceName read.sourceSurfaceType))) =
        .ok (completeType, clightType, .variable))
    (hidentifier :
      LP64ClightContext.context.identifier ("_tmp_" ++ toString index) = some identifier)
    (htype : ToClight.ofType LP64ClightContext.context surfaceType = .ok clightType)
    (hlowering :
      (ToClight.lowerStatement LP64ClightContext.context
        (.declare .automatic surfaceType ("_tmp_" ++ toString index)
          (some (.expression (.local read.sourceName read.sourceSurfaceType))))).run
          loweringState =
        .ok (statement, finalLoweringState))
    (temporaryLookup : targetLocals identifier = some (block, clightType))
    (cast :
      (clightModel program runtime).cast read.targetValue
          (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf
          clightType memory =
        some read.targetValue)
    (assignment :
      (clightModel program runtime).assign clightType memory block
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield read.targetValue finalMemory) :
    AllocationBufferedDeclaration program runtime projectionIds directContext function
      scope loweringState finalLoweringState targetLocals targetTemps allocation
      sourceState memory finalMemory index surfaceType
      (.local read.sourceName read.sourceSurfaceType) sourceValue := by
  obtain ⟨statement_eq, fresh, finalLocals, preserved⟩ :=
    ToClight.lower_local_declaration hdeclarationType hidentifier read.sourceBindingLookup
      hlowering
  let generatedLocal :=
    SemanticBridge.GeneratedLocalBindingCertificate.ofDeclarationLowering
      hdeclarationType hidentifier htype hlowering
  have concreteAssignment :
      Memory.assign program.composites clightType memory block
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield read.targetValue finalMemory := by
    simpa [clightModel] using assignment
  have casted :
      ClightSemantics.CastedValue (clightModel program runtime) clightType
        read.targetValue :=
    (byValueAssignment program runtime).castedAfterCast cast
  have different :
      ∀ {fvarId sourceValue}
        (inScope : scope.variables fvarId)
        (capturedRead : sourceState.read fvarId = some sourceValue),
        block ≠ (reads.capture inScope capturedRead).readBlock := by
    intro fvarId capturedValue inScope capturedRead blocks_eq
    let prior := reads.capture inScope capturedRead
    have names_ne : "_tmp_" ++ toString index ≠ prior.sourceName := by
      intro names_eq
      have priorLookup := prior.sourceBindingLookup
      rw [← names_eq, fresh] at priorLookup
      cases priorLookup
    have identifiers_ne : identifier ≠ prior.sourceBinding.identifier :=
      ToClight.Context.SourceIdentifiersInjective.identifiers_ne
        LP64ClightContext.sourceIdentifiersInjective names_ne hidentifier
        (localEntry.loweringIdentifiers prior.sourceBindingLookup)
    exact identifiers_ne
      (localEntry.localBlocksInjective temporaryLookup prior.sourceLocalLookup blocks_eq)
  exact {
    step :=
      ({ clightLeft :=
           ToClight.localExpr
             { sourceName := "_tmp_" ++ toString index, identifier := identifier,
               type := clightType, kind := .variable }
         clightRight := ToClight.decayArray (ToClight.localExpr read.sourceBinding)
         block := block
         offset := (clightModel program runtime).zeroOffset
         bitfield := (clightModel program runtime).fullBitfield
         rightValue := read.targetValue
         converted := read.targetValue
         lowering := by
           rw [← statement_eq]
           exact hlowering
         lvalue := by
           simpa [ToClight.localExpr] using
             (ClightSemantics.EvalLValue.local
               (temps := targetTemps) (memory := memory) temporaryLookup)
         rvalue := read.evaluation
         cast := cast
         assign := assignment } :
        SemanticBridge.ScalarStoreStep (clightModel program runtime)
          LP64ClightContext.context targetLocals targetTemps loweringState
          finalLoweringState memory finalMemory
          (.declare .automatic surfaceType ("_tmp_" ++ toString index)
            (some (.expression (.local read.sourceName read.sourceSurfaceType))))
        ).toGeneratedStatementStep
    temporary := {
      generatedLocal := generatedLocal
      readBlock := block
      targetValue := read.targetValue
      localLookup := temporaryLookup
      valueRelated := read.valueRelated
      casted := casted
      evaluation := by
        have byValue := generatedLocal_byValue_of_impureType generatedLocal typeEmission
        have assignedDereference :=
          (byValueAssignment program runtime).byValueReadback byValue casted assignment
        rw [generatedLocal_decay_of_impureType generatedLocal typeEmission]
        exact
          ClightSemantics.EvalExpr.lvalue
            (ClightSemantics.EvalLValue.local temporaryLookup) assignedDereference }
    finalRelation := by
      have written :=
        relation.writeAssignLocal temporaryLookup argumentId sourceValue concreteAssignment
      rwa [Runtime.State.write_of_read sourceRead] at written
    finalReads :=
      (reads.ofDistinctBlockAssignment different concreteAssignment).rebaseLoweringStatePreserving
        preserved
    finalLocalEntry := by
      refine JumpLocalEntry.rebaseLoweringStateWithAgreement ?_ localEntry
      intro name binding resolves
      rw [finalLocals] at resolves
      simp only [ToClight.findLocal?] at resolves
      split at resolves
      · rename_i names_eq
        cases resolves
        rw [← names_eq]
        exact hidentifier
      · exact localEntry.loweringIdentifiers resolves
    preservesLocals := preserved
    absentPreserved := by
      intro name names_ne absent
      rw [finalLocals]
      simp only [ToClight.findLocal?, Ne.symm names_ne, ↓reduceIte]
      exact absent
    assignment := ⟨clightType, read.targetValue, concreteAssignment⟩ }


/--
**The declaration of a buffered temporary**, for every program: for a self parameter of emitted
type `surfaceType` whose argument is a captured local of the same emitted type
(`JumpCapturedTypeReadiness`), the temporary `_tmp_<index>` not yet bound in the lowering state,
with its checked identifier listed among the function's automatic variables, the declaration
initialized by the argument's read executes as a checked statement step
(`AllocationBufferedDeclaration`).
-/
theorem AllocationCapturedLocalRead.bufferedTemporary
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
    {sourceState : Runtime.State}
    {memory : Memory.State}
    {parameter : Param .impure}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    {surfaceType : Surface.CType}
    {index : Nat}
    {identifier : Clight.Ident}
    {clightType : Clight.CType}
    (read :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation memory argumentId sourceValue)
    (sourceRead : sourceState.read argumentId = some sourceValue)
    (sourceTyped : SourceStateTyped directContext sourceState)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
        allocation sourceState memory)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
        targetLocals targetTemps allocation memory sourceState)
    (localEntry :
      JumpLocalEntry (clightModel program runtime) LP64ClightContext.context
        directContext function loweringState targetLocals)
    (types : Readiness.JumpCapturedTypeReadiness directContext parameter argumentId)
    (typeEmission : Direct.ofImpureType parameter.type = .ok surfaceType)
    (htype : ToClight.ofType LP64ClightContext.context surfaceType = .ok clightType)
    (hidentifier :
      LP64ClightContext.context.identifier ("_tmp_" ++ toString index) = some identifier)
    (fresh : ToClight.findLocal? ("_tmp_" ++ toString index) loweringState.locals = none)
    (member : (identifier, clightType) ∈ function.variables) :
    ∃ finalLoweringState finalMemory,
      Nonempty
        (AllocationBufferedDeclaration program runtime projectionIds directContext function
          scope loweringState finalLoweringState targetLocals targetTemps allocation
          sourceState memory finalMemory index surfaceType
          (.local read.sourceName read.sourceSurfaceType) sourceValue) := by
  obtain ⟨sourceType, emittedType, sourceTypeLookup, sourceTypeEmission,
      parameterTypeEmission⟩ := types
  have emittedType_eq : emittedType = surfaceType := by
    rw [typeEmission] at parameterTypeEmission
    exact (Except.ok.inj parameterTypeEmission).symm
  subst emittedType
  have sourceSurfaceType_eq : read.sourceSurfaceType = surfaceType := by
    have actual := Direct.Context.local_type read.argumentEmission sourceTypeLookup
    rw [sourceTypeEmission] at actual
    exact (Except.ok.inj actual).symm
  have sourceBindingType_eq : read.sourceBinding.type = clightType := by
    have translation := read.sourceTypeTranslation
    rw [sourceSurfaceType_eq, htype] at translation
    exact (Except.ok.inj translation).symm
  have hdeclarationType :
      ToClight.declarationType LP64ClightContext.context surfaceType
          (some (.expression (.local read.sourceName read.sourceSurfaceType))) =
        .ok (surfaceType, clightType, .variable) := by
    rcases Direct.ofImpureType_result_cases typeEmission with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [ToClight.declarationType, htype, Bind.bind, Except.bind, Pure.pure,
        Except.pure] <;>
      rfl
  have hlowering :=
    ToClight.lower_local_declaration_run hdeclarationType hidentifier
      read.sourceBindingLookup fresh
  rcases localEntry.functionAllocation.elim (·.variableLookup member) with ⟨block, temporaryLookup⟩
  have canonical : Scalar.CanonicalFor clightType read.targetValue :=
    (sourceTyped.generatedAt sourceRead sourceTypeLookup).canonicalFor sourceTypeEmission
      htype read.valueRelated.representation
  have decay :
      ToClight.decayArray (ToClight.localExpr read.sourceBinding) =
        ToClight.localExpr read.sourceBinding := by
    simpa only [AllocationCapturedLocalRead.generatedLocalBindingCertificate,
      SemanticBridge.GeneratedLocalBindingCertificate.ofResolution] using
      generatedLocal_decay_of_impureType read.generatedLocalBindingCertificate
        (Direct.Context.local_type read.argumentEmission sourceTypeLookup)
  have cast :
      (clightModel program runtime).cast read.targetValue
          (ToClight.decayArray (ToClight.localExpr read.sourceBinding)).typeOf
          clightType memory =
        some read.targetValue := by
    rw [decay]
    simp only [ToClight.localExpr, read.sourceKind, Clight.Expr.typeOf,
      sourceBindingType_eq]
    simpa [clightModel] using
      (Scalar.cast_canonical (Memory.scalarContext program.composites) canonical)
  have byValue : ClightSemantics.ByValueType clightType :=
    generatedLocal_byValue_of_impureType
      (SemanticBridge.GeneratedLocalBindingCertificate.ofDeclarationLowering
        hdeclarationType hidentifier htype hlowering) typeEmission
  obtain ⟨finalMemory, assignment⟩ :=
    relation.callerLocals.toStoresAvailable.scalar (value := read.targetValue) byValue
      temporaryLookup
  exact ⟨_, finalMemory,
    ⟨read.bufferedDeclaration sourceRead relation reads localEntry typeEmission
      hdeclarationType hidentifier htype hlowering temporaryLookup cast assignment⟩⟩

namespace AllocationBufferedTemporaryRead

/-- A store into a block other than the temporary's keeps the temporary's read. -/
noncomputable def ofDistinctBlockAssignment
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory assignedMemory : Memory.State}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : Runtime.Value}
    {assignedType : Clight.CType}
    {assignedBlock : Block}
    {assignedOffset : Offset}
    {assignedBitfield : Bitfield}
    {assignedValue : Value}
    (temporary :
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals
        targetTemps allocation memory index surfaceType sourceValue)
    (different : assignedBlock ≠ temporary.readBlock)
    (assignment :
      Memory.assign program.composites assignedType memory assignedBlock
        assignedOffset assignedBitfield assignedValue assignedMemory) :
    AllocationBufferedTemporaryRead program runtime loweringState targetLocals
      targetTemps allocation assignedMemory index surfaceType sourceValue where
  generatedLocal := temporary.generatedLocal
  readBlock := temporary.readBlock
  targetValue := temporary.targetValue
  localLookup := temporary.localLookup
  valueRelated := temporary.valueRelated
  casted := temporary.casted
  evaluation := by
    have readEvaluation := temporary.evaluation
    have localLookup := temporary.localLookup
    generalize hreadType : temporary.generatedLocal.binding.type = readType
      at localLookup readEvaluation ⊢
    cases readType
    case array element length attributes =>
      simp only [ToClight.localExpr, temporary.generatedLocal.kind,
        ToClight.decayArray, Clight.Expr.typeOf, hreadType]
        at readEvaluation ⊢
      exact
        ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
          localLookup readEvaluation
    all_goals
      simp only [ToClight.localExpr, temporary.generatedLocal.kind,
        ToClight.decayArray, Clight.Expr.typeOf, hreadType]
        at readEvaluation ⊢
      exact .lvalue
        (.local localLookup)
        (by
          have before :=
            ClightSemantics.EvalExpr.local_variable_dereference
              localLookup readEvaluation
          simp only [Clight.Expr.typeOf, clightModel,
            Memory.dereference] at before ⊢
          exact
            Memory.assign_preserves_other_dereference
              different assignment before)

/-- A lowering step that keeps the temporary's binding keeps the temporary's read. -/
def rebaseLoweringState
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {loweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory : Memory.State}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : Runtime.Value}
    (temporary :
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals
        targetTemps allocation memory index surfaceType sourceValue)
    (preserved :
      ∀ {binding : ToClight.LocalBinding},
        ToClight.findLocal? ("_tmp_" ++ toString index) loweringState.locals =
            some binding →
          ToClight.findLocal? ("_tmp_" ++ toString index) finalLoweringState.locals =
            some binding) :
    AllocationBufferedTemporaryRead program runtime finalLoweringState targetLocals
      targetTemps allocation memory index surfaceType sourceValue where
  generatedLocal :=
    .ofResolution temporary.generatedLocal.binding
      temporary.generatedLocal.typeTranslation temporary.generatedLocal.kind
      (preserved temporary.generatedLocal.resolves)
  readBlock := temporary.readBlock
  targetValue := temporary.targetValue
  localLookup := temporary.localLookup
  valueRelated := temporary.valueRelated
  casted := temporary.casted
  evaluation := temporary.evaluation

end AllocationBufferedTemporaryRead

/--
The copy of the temporary `_tmp_<index>` into the generated local of the self parameter
`parameter`: the temporary has the parameter's emitted type, the parameter's stack block, the
store of the temporary's value into it, and the state relation after the source state binds the
parameter to the saved source value.
-/
structure AllocationBufferedCopy
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (sourceState : Runtime.State)
    (initialMemory : Memory.State)
    (parameter : Param .impure)
    (index : Nat)
    (surfaceType : Surface.CType)
    (sourceValue : Runtime.Value)
    (temporary :
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals
        targetTemps allocation initialMemory index surfaceType sourceValue)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter) : Type where
  typeEmission :
    Direct.ofImpureType parameter.type = .ok surfaceType
  localEntry :
    JumpLocalEntry (clightModel program runtime)
      LP64ClightContext.context directContext function loweringState
      targetLocals
  destinationBlock : Block
  destinationLookup :
    targetLocals destination.generatedLocal.binding.identifier =
      some
        (destinationBlock, destination.generatedLocal.binding.type)
  finalMemory : Memory.State
  assignment :
    (clightModel program runtime).assign
      destination.generatedLocal.binding.type initialMemory
      destinationBlock (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield temporary.targetValue finalMemory
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites
      targetLocals allocation
      (sourceState.write parameter.fvarId sourceValue) finalMemory

namespace AllocationBufferedCopy

variable
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : Runtime.Value}
    {temporary :
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals
        targetTemps allocation initialMemory index surfaceType sourceValue}
    {destination :
      AllocationJumpDestination directContext function loweringState
        parameter}

/-- The exact Surface-C copy emitted for one buffered self parameter. -/
def surfaceStatement
    (_copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination) :
    Surface.Statement :=
  .assign
    (.local destination.destinationName destination.destinationSurfaceType)
    (.local ("_tmp_" ++ toString index) surfaceType)

/-- The temporary and the parameter's generated local have the same Clight type. -/
theorem bindingType_eq
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination) :
    temporary.generatedLocal.binding.type = destination.generatedLocal.binding.type := by
  have surfaceType_eq : surfaceType = destination.destinationSurfaceType :=
    Except.ok.inj
      (copy.typeEmission.symm.trans
        (parameterExpression_type destination.parameterEmission))
  subst surfaceType_eq
  exact Except.ok.inj
    (temporary.generatedLocal.typeTranslation.symm.trans
      destination.generatedLocal.typeTranslation)

/-- The copied value is casted for the parameter's generated local. -/
theorem casted
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination) :
    ClightSemantics.CastedValue (clightModel program runtime)
      destination.generatedLocal.binding.type temporary.targetValue :=
  copy.bindingType_eq ▸ temporary.casted

/-- The copy as a checked statement step: one store of the temporary into the parameter's
generated local, which keeps the lowering state and the local and temporary environments. -/
noncomputable def step
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination) :
    SemanticBridge.GeneratedStatementStep (clightModel program runtime)
      LP64ClightContext.context loweringState loweringState
      targetLocals targetLocals targetTemps targetTemps initialMemory copy.finalMemory
      copy.surfaceStatement := by
  have decay :=
    generatedLocal_decay_of_impureType temporary.generatedLocal copy.typeEmission
  have assignmentCast :
      (clightModel program runtime).cast temporary.targetValue
          (ToClight.decayArray
            (ToClight.localExpr temporary.generatedLocal.binding)).typeOf
          (ToClight.localExpr
            destination.generatedLocal.binding).typeOf
          initialMemory =
        some temporary.targetValue := by
    rw [decay]
    simp only [ToClight.localExpr, temporary.generatedLocal.kind,
      destination.generatedLocal.kind, Clight.Expr.typeOf, copy.bindingType_eq]
    exact copy.casted initialMemory
  have assignmentAtExpressionType :
      (clightModel program runtime).assign
          (ToClight.localExpr
            destination.generatedLocal.binding).typeOf
          initialMemory copy.destinationBlock
          (clightModel program runtime).zeroOffset
          (clightModel program runtime).fullBitfield temporary.targetValue
          copy.finalMemory := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind,
      Clight.Expr.typeOf] using copy.assignment
  have evaluateLeft :
      ClightSemantics.EvalLValue (clightModel program runtime)
        targetLocals targetTemps initialMemory
        (ToClight.localExpr destination.generatedLocal.binding)
        copy.destinationBlock
        (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield := by
    simpa [ToClight.localExpr, destination.generatedLocal.kind] using
      (ClightSemantics.EvalLValue.local
        (temps := targetTemps)
        (memory := initialMemory)
        copy.destinationLookup)
  exact
    (SemanticBridge.ScalarStoreStep.assignment
      (SemanticBridge.lower_local_lvalue LP64ClightContext.context
        loweringState destination.generatedLocal.binding
        destination.destinationName destination.destinationSurfaceType
        destination.generatedLocal.resolves destination.generatedLocal.kind)
      (SemanticBridge.lower_local_expression LP64ClightContext.context loweringState
        temporary.generatedLocal.binding ("_tmp_" ++ toString index) surfaceType
        temporary.generatedLocal.resolves)
      evaluateLeft temporary.evaluation
      assignmentCast assignmentAtExpressionType).toGeneratedStatementStep

/-- Read the newly bound self parameter through its exact generated local. -/
noncomputable def capturedRead
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination) :
    AllocationCapturedLocalRead program runtime directContext loweringState
      targetLocals targetTemps allocation copy.finalMemory parameter.fvarId
      sourceValue := by
  have assignedDereference :=
    (byValueAssignment program runtime).byValueReadback
      destination.byValue copy.casted copy.assignment
  have decay :=
    generatedLocal_decay_of_impureType destination.generatedLocal
      (parameterExpression_type destination.parameterEmission)
  exact {
    sourceName := destination.destinationName
    sourceSurfaceType := destination.destinationSurfaceType
    sourceBinding := destination.generatedLocal.binding
    readBlock := copy.destinationBlock
    targetValue := temporary.targetValue
    argumentEmission := destination.parameterLocalEmission
    sourceBindingLookup := destination.generatedLocal.resolves
    sourceTypeTranslation := destination.generatedLocal.typeTranslation
    sourceKind := destination.generatedLocal.kind
    sourceLocalLookup := copy.destinationLookup
    valueRelated := temporary.valueRelated
    targetObjectCasted := by
      intro _
      exact copy.casted
    evaluation := by
      rw [decay]
      simpa [ToClight.localExpr, destination.generatedLocal.kind] using
        ClightSemantics.EvalExpr.lvalue
          (ClightSemantics.EvalLValue.local copy.destinationLookup)
          assignedDereference
  }

/-- The parameter's stack block differs from the block of every lexical read. -/
theorem destinationBlock_ne
    {argumentId : FVarId}
    {argumentValue : Runtime.Value}
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination)
    (prior :
      AllocationCapturedLocalRead program runtime directContext loweringState
        targetLocals targetTemps allocation initialMemory argumentId argumentValue)
    (identifier_ne : argumentId ≠ parameter.fvarId) :
    copy.destinationBlock ≠ prior.readBlock := by
  have emittedNamesDistinct :
      destination.destinationName ≠ prior.sourceName :=
    copy.localEntry.localNamesInjective
      destination.parameterLocalEmission prior.argumentEmission
      (Ne.symm identifier_ne)
  have targetIdentifiersDistinct :
      destination.generatedLocal.binding.identifier ≠
        prior.sourceBinding.identifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      LP64ClightContext.sourceIdentifiersInjective
      emittedNamesDistinct
      (copy.localEntry.loweringIdentifiers
        destination.generatedLocal.resolves)
      (copy.localEntry.loweringIdentifiers
        prior.sourceBindingLookup)
  intro blocks_eq
  exact targetIdentifiersDistinct
    (copy.localEntry.localBlocksInjective
      copy.destinationLookup prior.sourceLocalLookup blocks_eq)

/-- The concrete store of the copy, at the memory layer. -/
theorem concreteAssignment
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination) :
    Memory.assign program.composites
      destination.generatedLocal.binding.type initialMemory
      copy.destinationBlock
      (clightModel program runtime).zeroOffset
      (clightModel program runtime).fullBitfield temporary.targetValue
      copy.finalMemory := by
  simpa [clightModel] using copy.assignment

/--
The copy keeps every prior lexical read and adds the newly bound self parameter to the
readable scope.
-/
noncomputable def afterCapturedReads
    {scope : Scope}
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext scope
        loweringState targetLocals targetTemps allocation initialMemory
        sourceState) :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addParam parameter) loweringState targetLocals targetTemps allocation
      copy.finalMemory
      (sourceState.write parameter.fvarId sourceValue) where
  capture := by
    intro capturedId capturedValue inScope capturedSourceRead
    change
      capturedId = parameter.fvarId ∨ scope.variables capturedId
      at inScope
    by_cases identifier_eq : capturedId = parameter.fvarId
    · subst capturedId
      have capturedValue_eq : capturedValue = sourceValue := by
        exact Option.some.inj (by
          simpa [Runtime.State.write, Runtime.State.read] using
            capturedSourceRead.symm)
      subst capturedValue
      exact copy.capturedRead
    · have name_ne :
          capturedId.name ≠ parameter.fvarId.name := by
        intro name_eq
        apply identifier_eq
        cases capturedId
        cases parameter.fvarId
        simp_all
      have priorRead :
          sourceState.read capturedId = some capturedValue := by
        rw [Runtime.State.read_write_of_name_ne sourceState
          parameter.fvarId capturedId sourceValue name_ne]
          at capturedSourceRead
        exact capturedSourceRead
      let prior := reads.capture (inScope.resolve_left identifier_eq) priorRead
      exact prior.ofDistinctBlockAssignment
        (copy.destinationBlock_ne prior identifier_eq) copy.concreteAssignment

/--
The copy keeps the read of every buffered temporary: an emitted parameter name is never a
temporary name, so the parameter's stack block differs from the temporary's.
-/
noncomputable def afterTemporary
    {otherIndex : Nat}
    {otherType : Surface.CType}
    {otherValue : Runtime.Value}
    (copy :
      AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination)
    (other :
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals
        targetTemps allocation initialMemory otherIndex otherType otherValue) :
    AllocationBufferedTemporaryRead program runtime loweringState targetLocals
      targetTemps allocation copy.finalMemory otherIndex otherType otherValue := by
  have identifiers_ne :
      destination.generatedLocal.binding.identifier ≠
        other.generatedLocal.binding.identifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      LP64ClightContext.sourceIdentifiersInjective
      (Direct.parameterExpression_name_ne_tailTemporary destination.parameterEmission
        otherIndex)
      (copy.localEntry.loweringIdentifiers destination.generatedLocal.resolves)
      (copy.localEntry.loweringIdentifiers other.generatedLocal.resolves)
  have blocks_ne : copy.destinationBlock ≠ other.readBlock := by
    intro blocks_eq
    exact identifiers_ne
      (copy.localEntry.localBlocksInjective copy.destinationLookup other.localLookup
        blocks_eq)
  exact other.ofDistinctBlockAssignment blocks_ne copy.concreteAssignment

end AllocationBufferedCopy

/--
Every buffered temporary of the parameter's type has a copy into the parameter's generated
local, for every program: the parameter's stack block is allocated at function entry, the
store of the temporary's casted value is available there, and the state relation follows the
source write of the parameter.
-/
theorem AllocationBufferedTemporaryRead.bufferedCopy
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {sourceState : Runtime.State}
    {initialMemory : Memory.State}
    {parameter : Param .impure}
    {index : Nat}
    {surfaceType : Surface.CType}
    {sourceValue : Runtime.Value}
    (temporary :
      AllocationBufferedTemporaryRead program runtime loweringState targetLocals
        targetTemps allocation initialMemory index surfaceType sourceValue)
    (destination :
      AllocationJumpDestination directContext function loweringState
        parameter)
    (typeEmission : Direct.ofImpureType parameter.type = .ok surfaceType)
    (relation :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState initialMemory)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function loweringState
        targetLocals) :
    Nonempty
      (AllocationBufferedCopy program runtime projectionIds directContext function
        loweringState targetLocals targetTemps allocation sourceState initialMemory
        parameter index surfaceType sourceValue temporary destination) := by
  rcases destination.allocatedBlock localEntry.functionAllocation with
    ⟨destinationBlock, destinationLookup⟩
  obtain ⟨finalMemory, assignment⟩ :=
    relation.callerLocals.toStoresAvailable.scalar
      (value := temporary.targetValue) destination.byValue destinationLookup
  have concreteAssignment :
      Memory.assign program.composites
        destination.generatedLocal.binding.type initialMemory
        destinationBlock (clightModel program runtime).zeroOffset
        (clightModel program runtime).fullBitfield temporary.targetValue
        finalMemory := by
    simpa [clightModel] using assignment
  exact ⟨{
    typeEmission := typeEmission
    localEntry := localEntry
    destinationBlock := destinationBlock
    destinationLookup := destinationLookup
    finalMemory := finalMemory
    assignment := assignment
    finalRelation :=
      relation.writeAssignLocal destinationLookup parameter.fvarId sourceValue
        concreteAssignment
  }⟩


/-- The parameters a buffered self tail call copies: those of the indexed triples whose argument
is not the parameter itself, in order. -/
def bufferedParameters :
    List ConstructorCorrespondence.IndexedTailCallTriple → List (Param .impure)
  | [] => []
  | (((parameter, argument), _), _) :: entries =>
      if Direct.parameterEqualsArgument parameter argument then
        bufferedParameters entries
      else
        parameter :: bufferedParameters entries

/--
The concrete reads of the temporaries of the indexed triples `entries` of a buffered self tail
call, with their saved source values `values`, one per copied triple: a triple whose argument is
the parameter itself has no temporary; every other one has the read of `_tmp_<index>` at the
parameter's emitted type.
-/
inductive BufferedTemporaries
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (loweringState : ToClight.State)
    (targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime))
    (targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime))
    (allocation : BlockAllocation)
    (memory : Memory.State) :
    List ConstructorCorrespondence.IndexedTailCallTriple → List Runtime.Value → Type where
  | nil :
      BufferedTemporaries program runtime loweringState targetLocals targetTemps allocation
        memory [] []
  | same
      {parameter : Param .impure} {argument : Arg .impure} {surfaceArgument : Surface.Expr}
      {index : Nat} {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
      {values : List Runtime.Value}
      (hsame : Direct.parameterEqualsArgument parameter argument = true)
      (tail :
        BufferedTemporaries program runtime loweringState targetLocals targetTemps allocation
          memory entries values) :
      BufferedTemporaries program runtime loweringState targetLocals targetTemps allocation
        memory ((((parameter, argument), surfaceArgument), index) :: entries) values
  | changed
      {parameter : Param .impure} {argument : Arg .impure} {surfaceArgument : Surface.Expr}
      {index : Nat} {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
      {value : Runtime.Value} {values : List Runtime.Value} {surfaceType : Surface.CType}
      (hsame : Direct.parameterEqualsArgument parameter argument = false)
      (typeEmission : Direct.ofImpureType parameter.type = .ok surfaceType)
      (temporary :
        AllocationBufferedTemporaryRead program runtime loweringState targetLocals
          targetTemps allocation memory index surfaceType value)
      (tail :
        BufferedTemporaries program runtime loweringState targetLocals targetTemps allocation
          memory entries values) :
      BufferedTemporaries program runtime loweringState targetLocals targetTemps allocation
        memory ((((parameter, argument), surfaceArgument), index) :: entries) (value :: values)

/-- Transport every temporary read of `BufferedTemporaries` along a map of single reads. -/
def BufferedTemporaries.map
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {loweringState finalLoweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {memory finalMemory : Memory.State}
    (transport :
      ∀ {index : Nat} {surfaceType : Surface.CType} {value : Runtime.Value},
        AllocationBufferedTemporaryRead program runtime loweringState targetLocals
            targetTemps allocation memory index surfaceType value →
          AllocationBufferedTemporaryRead program runtime finalLoweringState targetLocals
            targetTemps allocation finalMemory index surfaceType value) :
    {entries : List ConstructorCorrespondence.IndexedTailCallTriple} →
    {values : List Runtime.Value} →
    BufferedTemporaries program runtime loweringState targetLocals targetTemps allocation
        memory entries values →
      BufferedTemporaries program runtime finalLoweringState targetLocals targetTemps
        allocation finalMemory entries values
  | _, _, .nil => .nil
  | _, _, .same hsame tail => .same hsame (tail.map transport)
  | _, _, .changed hsame typeEmission temporary tail =>
      .changed hsame typeEmission (transport temporary) (tail.map transport)

/--
The copies of a buffered self tail call for the indexed triples `entries`, from the source state
`sourceState` to the state `boundState` that binds the copied parameters: the emitted copies as
checked statement steps, which keep the lowering state and the local and temporary environments,
the state relation at `boundState`, the reads of `scope` and of the copied parameters, and the
preservation of every set of valid blocks disjoint from the local blocks.
-/
structure AllocationBufferedCopies
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context)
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
  copies : List Surface.Statement
  finalMemory : Memory.State
  statements :
    SemanticBridge.FilterMapGeneratedStatementResources (clightModel program runtime)
      LP64ClightContext.context ConstructorCorrespondence.emitTailCopy entries
      loweringState loweringState targetLocals targetLocals targetTemps targetTemps
      initialMemory finalMemory copies
  finalRelation :
    GeneratedFunctionStateRelation projectionIds program.composites targetLocals
      allocation boundState finalMemory
  finalReads :
    ScopedCapturedReadBoundary program runtime directContext
      (scope.addParams (bufferedParameters entries)) loweringState targetLocals targetTemps
      allocation finalMemory boundState
  reservedPreservation :
    ∀ {reserved : Block → Prop} {earlier : Memory.State},
      (∀ block, reserved block → earlier.validBlock block) →
      (∀ {identifier block type},
        targetLocals identifier = some (block, type) → ¬ reserved block) →
      earlier.PreservesReservedBlocks reserved initialMemory →
      earlier.PreservesReservedBlocks reserved finalMemory

/--
**The copies of a buffered self tail call**, for every program: from the temporaries of the
indexed triples `entries`, a generated destination for each of their parameters, the state
relation and the reads of `scope`, the emitted copies execute as checked statement steps to the
source state that binds the copied parameters to the saved values.
-/
theorem bufferedCopies
    (primitives : Runtime.Primitives)
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function loweringState
        targetLocals) :
    ∀ {entries : List ConstructorCorrespondence.IndexedTailCallTriple}
      {values : List Runtime.Value} {scope : Scope}
      {sourceState boundState : Runtime.State} {memory : Memory.State},
      BufferedTemporaries program runtime loweringState targetLocals targetTemps allocation
          memory entries values →
      (∀ entry ∈ entries,
        Nonempty
          (AllocationJumpDestination directContext function loweringState entry.1.1.1)) →
      bindParams (Runtime.model primitives) (bufferedParameters entries) values
          sourceState =
        some boundState →
      GeneratedFunctionStateRelation projectionIds program.composites targetLocals
          allocation sourceState memory →
      ScopedCapturedReadBoundary program runtime directContext scope loweringState
          targetLocals targetTemps allocation memory sourceState →
      Nonempty
        (AllocationBufferedCopies program runtime projectionIds directContext scope
          loweringState targetLocals targetTemps allocation boundState memory entries) := by
  intro entries
  induction entries with
  | nil =>
      intro values scope sourceState boundState memory temporaries _ binding relation reads
      cases temporaries
      simp only [bufferedParameters, bindParams] at binding
      cases binding
      exact ⟨{
        copies := []
        finalMemory := memory
        statements := .nil loweringState targetLocals targetTemps memory
        finalRelation := relation
        finalReads := reads
        reservedPreservation := fun _ _ frame => frame }⟩
  | cons entry entries induction =>
      intro values scope sourceState boundState memory temporaries destinations binding
        relation reads
      cases temporaries with
      | same hsame tail =>
          simp only [bufferedParameters, hsame, ite_true] at binding
          rcases induction tail
              (fun entry member => destinations entry (List.mem_cons_of_mem _ member))
              binding relation reads with
            ⟨result⟩
          exact ⟨{
            copies := result.copies
            finalMemory := result.finalMemory
            statements :=
              .skip (ConstructorCorrespondence.emitTailCopy_same hsame) result.statements
            finalRelation := result.finalRelation
            finalReads := by
              simpa only [bufferedParameters, hsame, ite_true] using result.finalReads
            reservedPreservation := result.reservedPreservation }⟩
      | @changed parameter argument surfaceArgument index _ value values surfaceType
          hsame typeEmission temporary tail =>
          simp only [bufferedParameters, hsame, Bool.false_eq_true, ite_false,
            bindParams] at binding
          rcases destinations _ List.mem_cons_self with ⟨destination⟩
          rcases temporary.bufferedCopy destination typeEmission relation localEntry with
            ⟨copy⟩
          rcases induction (tail.map fun other => copy.afterTemporary other)
              (fun entry member => destinations entry (List.mem_cons_of_mem _ member))
              binding copy.finalRelation (copy.afterCapturedReads reads) with
            ⟨result⟩
          exact ⟨{
            copies := copy.surfaceStatement :: result.copies
            finalMemory := result.finalMemory
            statements :=
              .statement
                (ConstructorCorrespondence.emitTailCopy_changed hsame typeEmission
                  destination.parameterEmission)
                copy.step result.statements
            finalRelation := result.finalRelation
            finalReads := by
              simpa only [bufferedParameters, hsame, Bool.false_eq_true, ite_false,
                Scope.addParams] using result.finalReads
            reservedPreservation := fun valid unreserved frame =>
              result.reservedPreservation valid unreserved <|
                frame.assignLocation (unreserved copy.destinationLookup)
                  (by simpa [clightModel, Memory.assign] using copy.assignment) }⟩

end CertiLean.CompCert.V318.Concrete.Runtime
