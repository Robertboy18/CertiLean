/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Locals.Params

/-!
# Generated-local stores at jumps

Function-entry and store facts for generated jump-parameter assignments, stated
independently of the recursive source/target relation. `LocalNamesInjective`
says that distinct internalized source locals get distinct emitted C names.
`JumpLocalEntry` says that the Clight local environment realizes every
generated variable visible at an entry.

The store boundary comes next. It consists of the CompCert memory and store-availability
laws, `JumpValueCastCompatibility`, and the exact destinations
`JumpDestinationEmission` and `JumpDestination` with their
boundaries over a parameter suffix. It also proves that locals with impure-LCNF types
use by-value access, and it defines the store certificates
`JumpParameterAssignment`, `JumpScalarStore` and
`JumpScalarStoreSetup`, which obtain readback and value relatedness from the
shared laws.

Finally, captured reads and the whole `JumpCapturedReadBoundary` are transported one
assignment at a time across stores to locals with other names, lowering and temporary
bookkeeping, the `lean_box(0)` call and the parameter store itself. As a result, every
source local readable after the assignment keeps an exact generated-Clight read.
-/

/-!
## Generated-local allocation at an entry

This module contains the function-entry facts shared by recursive
simulation and generated jump-parameter stores.  They are independent of the
recursive source/target relation, so keeping them here prevents the low-level
store boundary from depending on the high-level execution induction.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318

/--
The resolver assigns distinct emitted C identifiers to distinct
internalized source locals.
-/
def LocalNamesInjective (context : Direct.Context) : Prop :=
  ∀ {leftId rightId : Lean.FVarId}
      {leftName rightName : String}
      {leftType rightType : Surface.CType},
    context.local leftId = .ok (.local leftName leftType) →
    context.local rightId = .ok (.local rightName rightType) →
    leftId ≠ rightId →
    leftName ≠ rightName

/--
The actual Clight local environment realizes every generated variable visible
at one recursive entry.

This is the memory-allocation half of function entry. It deliberately carries
no source values and no instruction-specific execution facts.
-/
structure JumpLocalEntry
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model) : Prop where
  loweringIdentifiers :
    loweringState.SourceIdentifiersAgree clightContext
  localNamesInjective :
    LocalNamesInjective directContext
  localBlocksInjective :
    targetLocals.BlocksInjective
  functionAllocation :
    ClightSemantics.FunctionEntry1LocalAllocation model function
      targetLocals

namespace JumpLocalEntry

/--
Re-index the generated-local allocation invariant after a lowering step that
preserves the local-binding list.
-/
theorem rebaseLoweringState
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (entry :
      JumpLocalEntry model clightContext directContext
        function initialLoweringState targetLocals) :
    JumpLocalEntry model clightContext directContext
      function finalLoweringState targetLocals where
  loweringIdentifiers := by
    intro name binding resolves
    exact entry.loweringIdentifiers (by
      simpa only [localsEqual] using resolves)
  localNamesInjective := entry.localNamesInjective
  localBlocksInjective := entry.localBlocksInjective
  functionAllocation := entry.functionAllocation

/--
Re-index the generated-local allocation invariant after lowering extends the
local stack and independently proves identifier agreement for the final state.
-/
theorem rebaseLoweringStateWithAgreement
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    (finalAgreement :
      finalLoweringState.SourceIdentifiersAgree clightContext)
    (entry :
      JumpLocalEntry model clightContext directContext
        function initialLoweringState targetLocals) :
    JumpLocalEntry model clightContext directContext
      function finalLoweringState targetLocals where
  loweringIdentifiers := finalAgreement
  localNamesInjective := entry.localNamesInjective
  localBlocksInjective := entry.localBlocksInjective
  functionAllocation := entry.functionAllocation

end JumpLocalEntry

end LeanCodegen.EmitC.Simulation

/-!
## Jump-entry transport

A generated join assignment changes both the concrete source local state and
one Clight stack local. Recursive simulation of the selected join body needs
more than the restored heap/memory relation: every source local readable after
the assignment must again have an exact generated-Clight read certificate.

This module proves that transport one assignment at a time. Its premises are
the two representation properties genuinely needed at this boundary:

* distinct internalized source locals have distinct emitted C names;
* the exact scalar store admits CompCert readback for the converted value.

Neither premise assumes the jump simulation or its conclusion.
-/

namespace LeanCodegen.EmitC.Simulation

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.EmitC.RuntimeRefinement

/--
CompCert-facing scalar facts shared by every generated jump-parameter store.

This emitter-side name is an alias for the reusable Clight semantic
package. The concrete CompCert 3.18 proof is shared with every other scalar
assignment boundary.
-/
abbrev JumpAssignmentMemoryLaws
    (model : ClightSemantics.Model) :=
  ClightSemantics.ByValueAssignmentLaws model

/--
CompCert-facing preservation of writable storage for all generated scalar
locals after one jump-parameter assignment.
-/
abbrev JumpStoreAvailabilityLaws
    (model : ClightSemantics.Model) :=
  ClightSemantics.ByValueLocalStorePreservation model

/--
Successful C casts used by generated parameter assignments preserve the
source/runtime value representation relation.
-/
structure JumpValueCastCompatibility
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement rt model clightContext) : Prop where
  preserves :
    ∀ {sourceValue : rt.Value}
      {targetValue converted : model.Value}
      {sourceType targetType : Clight.CType}
      {memory : model.Memory},
      refinement.ValueRelation sourceValue targetValue →
      model.cast targetValue sourceType targetType memory =
        some converted →
      refinement.ValueRelation sourceValue converted

/--
The exact generated C local targeted by one jump parameter.

This certificate contains only emitter and runtime-target facts. In
particular, it does not choose a Clight block, memory, cast result, or store.
Those facts are supplied separately from the actual recursive entry and the
concrete operation being executed.
-/
structure JumpDestinationEmission
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (parameter : Param .impure)
    extends
      JoinParameterLocal directContext clightContext
        loweringState parameter where
  parameterTarget :
    refinement.ParameterTarget parameter.fvarId
      (ToClight.localExpr generatedLocal.binding)

namespace JumpDestinationEmission

end JumpDestinationEmission

/--
One emitted jump destination after checked function lowering has established
that its exact identifier/type pair is allocated by the current function.
-/
structure JumpDestination
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (parameter : Param .impure)
    extends
      JumpDestinationEmission refinement directContext
        loweringState parameter where
  functionMember :
    (generatedLocal.binding.identifier, generatedLocal.binding.type) ∈
      function.variables

/--
Emitter/runtime destinations for every parameter in one remaining jump
suffix, before function-variable membership is attached.
-/
def JumpDestinationEmissionBoundary
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (parameters : List (Param .impure)) : Prop :=
  ∀ parameter ∈ parameters,
    Nonempty
      (JumpDestinationEmission refinement directContext
        loweringState parameter)

/--
Emitted destinations for every parameter in one remaining jump suffix.
-/
def JumpDestinationBoundary
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (function : Clight.Function)
    (loweringState : ToClight.State)
    (parameters : List (Param .impure)) : Prop :=
  ∀ parameter ∈ parameters,
    Nonempty
      (JumpDestination refinement directContext function
        loweringState parameter)

namespace JumpDestination

/-- Attach checked function-variable membership to one emitted destination. -/
def ofEmission
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    (emission :
      JumpDestinationEmission refinement directContext
        loweringState parameter)
    (functionMember :
      (emission.generatedLocal.binding.identifier,
          emission.generatedLocal.binding.type) ∈
        function.variables) :
    JumpDestination refinement directContext function
      loweringState parameter where
  toJumpDestinationEmission := emission
  functionMember := functionMember

/--
Re-index an exact destination after lowering changes only temporary or
string-table bookkeeping and leaves the generated local list unchanged.
-/
def rebaseLoweringState
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {parameter : Param .impure}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (destination :
      JumpDestination refinement directContext
        function initialLoweringState parameter) :
    JumpDestination refinement directContext
      function finalLoweringState parameter where
  destinationName := destination.destinationName
  destinationSurfaceType := destination.destinationSurfaceType
  generatedLocal :=
    SemanticBridge.GeneratedLocalBindingCertificate.ofResolution
      destination.generatedLocal.binding
      destination.generatedLocal.typeTranslation
      destination.generatedLocal.kind
      (by
        simpa only [localsEqual] using
          destination.generatedLocal.resolves)
  parameterEmission := destination.parameterEmission
  parameterLocalEmission := destination.parameterLocalEmission
  functionMember := destination.functionMember
  parameterTarget := by
    change refinement.ParameterTarget parameter.fvarId
      (ToClight.localExpr destination.generatedLocal.binding)
    exact destination.parameterTarget

end JumpDestination

namespace JumpDestinationBoundary

/-- Select the exact emitted destination for the head parameter. -/
theorem head
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    (destinations :
      JumpDestinationBoundary refinement directContext
        function loweringState (parameter :: parameters)) :
    Nonempty
      (JumpDestination refinement directContext function
        loweringState parameter) :=
  destinations parameter (by simp)

/-- Restrict exact emitted destinations to the remaining parameter suffix. -/
theorem tail
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {parameter : Param .impure}
    {parameters : List (Param .impure)}
    (destinations :
      JumpDestinationBoundary refinement directContext
        function loweringState (parameter :: parameters)) :
    JumpDestinationBoundary refinement directContext function
      loweringState parameters := by
  intro candidate member
  exact destinations candidate (by simp [member])

/-- Re-index every remaining destination across a local-preserving step. -/
theorem rebaseLoweringState
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {initialLoweringState finalLoweringState : ToClight.State}
    {parameters : List (Param .impure)}
    (localsEqual :
      finalLoweringState.locals = initialLoweringState.locals)
    (destinations :
      JumpDestinationBoundary refinement directContext
        function initialLoweringState parameters) :
    JumpDestinationBoundary refinement directContext function
      finalLoweringState parameters := by
  intro parameter member
  rcases destinations parameter member with ⟨destination⟩
  exact ⟨destination.rebaseLoweringState localsEqual⟩

end JumpDestinationBoundary

/--
Successful parameter emission exposes the exact impure-type
translation stored in the emitted local expression.
-/
theorem parameterExpression_type
    {parameter : Param .impure}
    {name : String}
    {surfaceType : Surface.CType}
    (emission :
      Direct.parameterExpression parameter =
        .ok (.local name surfaceType)) :
    Direct.ofImpureType parameter.type = .ok surfaceType :=
  Direct.parameterExpression_type emission

/--
Every local produced from a successful impure-LCNF parameter type uses
CompCert's scalar `By_value` access mode.
-/
theorem generatedLocal_byValue_of_impureType
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {leanType : Lean.Expr}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        loweringState surfaceType name)
    (typeEmission :
      Direct.ofImpureType leanType = .ok surfaceType) :
    ClightSemantics.ByValueType generatedLocal.binding.type := by
  rcases Direct.ofImpureType_result_cases typeEmission with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    rw [← type_eq]
    exact .float .f64 Clight.noAttr
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    rw [← type_eq]
    exact .float .f32 Clight.noAttr
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    rw [← type_eq]
    exact .int .i8 .unsigned Clight.noAttr
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    rw [← type_eq]
    exact .int .i16 .unsigned Clight.noAttr
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType, ToClight.intType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    rw [← type_eq]
    exact .int .i32 .unsigned Clight.noAttr
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    rw [← type_eq]
    exact .long .unsigned Clight.noAttr
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType, ToClight.sizeType] at typeTranslation
    split at typeTranslation
    · have type_eq := Except.ok.inj typeTranslation
      rw [← type_eq]
      exact .int .i32 .unsigned Clight.noAttr
    · split at typeTranslation
      · have type_eq := Except.ok.inj typeTranslation
        rw [← type_eq]
        exact .long .unsigned Clight.noAttr
      · contradiction
  · have typeTranslation := generatedLocal.typeTranslation
    simp only [ToClight.ofType, Surface.CType.leanObjectPointer,
      Bind.bind, Pure.pure, Except.bind, Except.pure] at typeTranslation
    have type_eq := Except.ok.inj typeTranslation
    rw [← type_eq]
    exact .pointer clightContext.leanObjectType Clight.noAttr

/--
The exact generated local and CompCert memory facts for one completed
join-parameter assignment.
-/
structure JumpParameterAssignment
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (sourceState : Runtime.State)
    (memory memory' : model.Memory)
    (parameter : Param .impure)
    (sourceValue : Runtime.Value) : Type where
  destinationName : String
  destinationSurfaceType : Surface.CType
  generatedLocal :
    SemanticBridge.GeneratedLocalBindingCertificate clightContext
      loweringState destinationSurfaceType destinationName
  block : model.Block
  converted : model.Value
  convertedCasted :
    ClightSemantics.CastedValue model generatedLocal.binding.type converted
  parameterEmission :
    Direct.parameterExpression parameter =
      .ok (.local destinationName destinationSurfaceType)
  parameterLocalEmission :
    directContext.local parameter.fvarId =
      .ok (.local destinationName destinationSurfaceType)
  typeEmission :
    Direct.ofImpureType parameter.type = .ok destinationSurfaceType
  loweringIdentifiers :
    loweringState.SourceIdentifiersAgree clightContext
  localNamesInjective :
    LocalNamesInjective directContext
  localBlocksInjective :
    targetLocals.BlocksInjective
  localLookup :
    targetLocals generatedLocal.binding.identifier =
      some (block, generatedLocal.binding.type)
  assignment :
    model.assign generatedLocal.binding.type memory block
      model.zeroOffset model.fullBitfield converted memory'
  readback :
    ClightSemantics.AssignmentReadback model
      generatedLocal.binding.type converted
  convertedRelated :
    refinement.ValueRelation sourceValue converted

/--
Raw exact evidence for one generated scalar parameter store.

Unlike `JumpParameterAssignment`, this certificate does not ask the
caller to prove readback or converted-value relatedness separately. Those
fields are derived by `toParameterAssignment` from the shared CompCert memory
laws and the runtime cast-compatibility theorem.
-/
structure JumpScalarStore
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (memory memory' : model.Memory)
    (parameter : Param .impure)
    (sourceValue : Runtime.Value)
    (targetValue : model.Value)
    (sourceType : Clight.CType) : Type where
  destinationName : String
  destinationSurfaceType : Surface.CType
  generatedLocal :
    SemanticBridge.GeneratedLocalBindingCertificate clightContext
      loweringState destinationSurfaceType destinationName
  block : model.Block
  converted : model.Value
  parameterEmission :
    Direct.parameterExpression parameter =
      .ok (.local destinationName destinationSurfaceType)
  parameterLocalEmission :
    directContext.local parameter.fvarId =
      .ok (.local destinationName destinationSurfaceType)
  parameterTarget :
    refinement.ParameterTarget parameter.fvarId
      (ToClight.localExpr generatedLocal.binding)
  loweringIdentifiers :
    loweringState.SourceIdentifiersAgree clightContext
  localNamesInjective :
    LocalNamesInjective directContext
  localBlocksInjective :
    targetLocals.BlocksInjective
  localLookup :
    targetLocals generatedLocal.binding.identifier =
      some (block, generatedLocal.binding.type)
  cast :
    model.cast targetValue sourceType generatedLocal.binding.type memory =
      some converted
  assignment :
    model.assign generatedLocal.binding.type memory block
      model.zeroOffset model.fullBitfield converted memory'

/--
The exact generated destination and successful cast for one jump-parameter
assignment, before choosing the successor memory produced by the store.
-/
structure JumpScalarStoreSetup
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext)
    (directContext : Direct.Context)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (memory : model.Memory)
    (parameter : Param .impure)
    (sourceValue : Runtime.Value)
    (targetValue : model.Value)
    (sourceType : Clight.CType) : Type where
  destinationName : String
  destinationSurfaceType : Surface.CType
  generatedLocal :
    SemanticBridge.GeneratedLocalBindingCertificate clightContext
      loweringState destinationSurfaceType destinationName
  block : model.Block
  converted : model.Value
  parameterEmission :
    Direct.parameterExpression parameter =
      .ok (.local destinationName destinationSurfaceType)
  parameterLocalEmission :
    directContext.local parameter.fvarId =
      .ok (.local destinationName destinationSurfaceType)
  parameterTarget :
    refinement.ParameterTarget parameter.fvarId
      (ToClight.localExpr generatedLocal.binding)
  loweringIdentifiers :
    loweringState.SourceIdentifiersAgree clightContext
  localNamesInjective :
    LocalNamesInjective directContext
  localBlocksInjective :
    targetLocals.BlocksInjective
  localLookup :
    targetLocals generatedLocal.binding.identifier =
      some (block, generatedLocal.binding.type)
  cast :
    model.cast targetValue sourceType generatedLocal.binding.type memory =
      some converted

namespace JumpParameterAssignment

/--
Package one exact scalar assignment using the shared CompCert memory laws and
the runtime representation's cast compatibility.
-/
noncomputable def ofScalarStore
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {sourceState : Runtime.State}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    {destinationName : String}
    {destinationSurfaceType : Surface.CType}
    (memoryLaws :
      JumpAssignmentMemoryLaws model)
    (castCompatibility :
      JumpValueCastCompatibility refinement)
    (generatedLocal :
      SemanticBridge.GeneratedLocalBindingCertificate clightContext
        loweringState destinationSurfaceType destinationName)
    (block : model.Block)
    (targetValue converted : model.Value)
    (parameterEmission :
      Direct.parameterExpression parameter =
        .ok (.local destinationName destinationSurfaceType))
    (parameterLocalEmission :
      directContext.local parameter.fvarId =
        .ok (.local destinationName destinationSurfaceType))
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (localNamesInjective :
      LocalNamesInjective directContext)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (localLookup :
      targetLocals generatedLocal.binding.identifier =
        some (block, generatedLocal.binding.type))
    (sourceRelated :
      refinement.ValueRelation sourceValue targetValue)
    (sourceType : Clight.CType)
    (cast :
      model.cast targetValue sourceType generatedLocal.binding.type
          memory =
        some converted)
    (assignment :
      model.assign generatedLocal.binding.type memory block
        model.zeroOffset model.fullBitfield converted memory') :
    JumpParameterAssignment refinement directContext
      loweringState targetLocals targetTemps sourceState memory memory'
      parameter sourceValue where
  destinationName := destinationName
  destinationSurfaceType := destinationSurfaceType
  generatedLocal := generatedLocal
  block := block
  converted := converted
  convertedCasted := memoryLaws.castedAfterCast cast
  parameterEmission := parameterEmission
  parameterLocalEmission := parameterLocalEmission
  typeEmission := parameterExpression_type parameterEmission
  loweringIdentifiers := loweringIdentifiers
  localNamesInjective := localNamesInjective
  localBlocksInjective := localBlocksInjective
  localLookup := localLookup
  assignment := assignment
  readback :=
    memoryLaws.byValueReadback
      (generatedLocal_byValue_of_impureType generatedLocal
        (parameterExpression_type parameterEmission))
      (memoryLaws.castedAfterCast cast)
  convertedRelated :=
    castCompatibility.preserves sourceRelated cast

/-- The generated parameter local evaluates at the exact scalar store slot. -/
theorem evalLeft
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {sourceState : Runtime.State}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    (assignment :
      JumpParameterAssignment refinement directContext
        loweringState targetLocals targetTemps sourceState memory memory'
        parameter sourceValue) :
    ClightSemantics.EvalLValue model targetLocals targetTemps memory
      (ToClight.localExpr assignment.generatedLocal.binding)
      assignment.block model.zeroOffset model.fullBitfield := by
  simpa [ToClight.localExpr, assignment.generatedLocal.kind] using
    ClightSemantics.EvalLValue.local assignment.localLookup

/-- The stored type is exactly the type of the generated local lvalue. -/
theorem assignLocal
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {sourceState : Runtime.State}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    (assignment :
      JumpParameterAssignment refinement directContext
        loweringState targetLocals targetTemps sourceState memory memory'
        parameter sourceValue) :
    model.assign
      (ToClight.localExpr assignment.generatedLocal.binding).typeOf
      memory assignment.block model.zeroOffset model.fullBitfield
      assignment.converted memory' := by
  simpa [ToClight.localExpr, assignment.generatedLocal.kind,
    Clight.Expr.typeOf] using
    assignment.assignment

end JumpParameterAssignment

namespace JumpScalarStoreSetup

/--
Combine the actual emitted destination with its allocation in the current
Clight local environment and one successful scalar cast.
-/
theorem ofDestination
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {function : Clight.Function}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {memory : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    {targetValue converted : model.Value}
    {sourceType : Clight.CType}
    (destination :
      JumpDestination refinement directContext function
        loweringState parameter)
    (localEntry :
      JumpLocalEntry model clightContext directContext
        function loweringState targetLocals)
    (cast :
      model.cast targetValue sourceType
          destination.generatedLocal.binding.type memory =
        some converted) :
    Nonempty
      (JumpScalarStoreSetup refinement directContext loweringState
        targetLocals memory parameter sourceValue targetValue sourceType) := by
  rcases localEntry.functionAllocation.variableLookup
      destination.functionMember with
    ⟨block, localLookup⟩
  exact ⟨{
    destinationName := destination.destinationName
    destinationSurfaceType := destination.destinationSurfaceType
    generatedLocal := destination.generatedLocal
    block := block
    converted := converted
    parameterEmission := destination.parameterEmission
    parameterLocalEmission := destination.parameterLocalEmission
    parameterTarget := by
      change refinement.ParameterTarget parameter.fvarId
        (ToClight.localExpr destination.generatedLocal.binding)
      exact destination.parameterTarget
    loweringIdentifiers := localEntry.loweringIdentifiers
    localNamesInjective := localEntry.localNamesInjective
    localBlocksInjective := localEntry.localBlocksInjective
    localLookup := localLookup
    cast := cast
  }⟩

/-- Attach a concrete successor-memory assignment to a prepared scalar store. -/
def toStore
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    {targetValue : model.Value}
    {sourceType : Clight.CType}
    (setup :
      JumpScalarStoreSetup refinement directContext loweringState
        targetLocals memory parameter sourceValue targetValue sourceType)
    (assignment :
      model.assign setup.generatedLocal.binding.type memory setup.block
        model.zeroOffset model.fullBitfield setup.converted memory') :
    JumpScalarStore refinement directContext loweringState
      targetLocals memory memory' parameter sourceValue targetValue
      sourceType where
  destinationName := setup.destinationName
  destinationSurfaceType := setup.destinationSurfaceType
  generatedLocal := setup.generatedLocal
  block := setup.block
  converted := setup.converted
  parameterEmission := setup.parameterEmission
  parameterLocalEmission := setup.parameterLocalEmission
  parameterTarget := setup.parameterTarget
  loweringIdentifiers := setup.loweringIdentifiers
  localNamesInjective := setup.localNamesInjective
  localBlocksInjective := setup.localBlocksInjective
  localLookup := setup.localLookup
  cast := setup.cast
  assignment := assignment

/--
Writable storage for the actual generated local constructs the concrete
successor memory and assignment consumed by `toStore`.
-/
theorem exists_assign
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {memory : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    {targetValue : model.Value}
    {sourceType : Clight.CType}
    (setup :
      JumpScalarStoreSetup refinement directContext loweringState
        targetLocals memory parameter sourceValue targetValue sourceType)
    (storesAvailable :
      ClightSemantics.ByValueLocalStoreAvailable
        model targetLocals memory) :
    ∃ memory' : model.Memory,
      model.assign setup.generatedLocal.binding.type memory setup.block
        model.zeroOffset model.fullBitfield setup.converted memory' := by
  have destinationByValue :
      ClightSemantics.ByValueType setup.generatedLocal.binding.type :=
    generatedLocal_byValue_of_impureType setup.generatedLocal
      (parameterExpression_type setup.parameterEmission)
  obtain ⟨memory', assignment⟩ :=
    storesAvailable destinationByValue setup.localLookup
  exact ⟨memory', assignment⟩

end JumpScalarStoreSetup

namespace JumpScalarStore

/--
Complete one raw scalar store with the general CompCert readback facts and the
runtime's cast-compatibility theorem.
-/
noncomputable def toParameterAssignment
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    {targetValue : model.Value}
    {sourceType : Clight.CType}
    (store :
      JumpScalarStore refinement directContext loweringState
        targetLocals memory memory' parameter sourceValue targetValue
        sourceType)
    (memoryLaws :
      JumpAssignmentMemoryLaws model)
    (castCompatibility :
      JumpValueCastCompatibility refinement)
    (sourceRelated :
      refinement.ValueRelation sourceValue targetValue)
    {targetTemps : ClightSemantics.TempEnvironment model}
    {sourceState : Runtime.State} :
    JumpParameterAssignment refinement directContext
      loweringState targetLocals targetTemps sourceState memory memory'
      parameter sourceValue :=
  JumpParameterAssignment.ofScalarStore
    memoryLaws castCompatibility store.generatedLocal store.block
    targetValue store.converted store.parameterEmission
    store.parameterLocalEmission store.loweringIdentifiers
    store.localNamesInjective store.localBlocksInjective store.localLookup
    sourceRelated sourceType store.cast store.assignment

/--
The raw cast target is definitionally the type carried by the generated local
lvalue used in the emitted assignment.
-/
theorem castLocal
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    {targetValue : model.Value}
    {sourceType : Clight.CType}
    (store :
      JumpScalarStore refinement directContext loweringState
        targetLocals memory memory' parameter sourceValue targetValue
        sourceType) :
    model.cast targetValue sourceType
        (ToClight.localExpr store.generatedLocal.binding).typeOf memory =
      some store.converted := by
  simpa [ToClight.localExpr, store.generatedLocal.kind,
    Clight.Expr.typeOf] using store.cast

end JumpScalarStore

namespace CapturedLocalRead

/--
Preserve one generated local read across a store to a differently named
generated local.
-/
noncomputable def preservedByDistinctAssignment
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {argumentId : FVarId}
    {sourceValue : Runtime.Value}
    (read :
      CapturedLocalRead refinement directContext loweringState targetLocals
        targetTemps memory argumentId sourceValue)
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {destinationName : String}
    {destinationBinding : ToClight.LocalBinding}
    {assignedBlock : model.Block}
    {assignedValue : model.Value}
    (namesDistinct :
      destinationName ≠ read.sourceName)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (assignment :
      model.assign destinationBinding.type memory assignedBlock
        model.zeroOffset model.fullBitfield assignedValue memory') :
    CapturedLocalRead refinement directContext loweringState targetLocals
      targetTemps memory' argumentId sourceValue := by
  have identifiersDistinct :
      destinationBinding.identifier ≠ read.sourceBinding.identifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      boundary.sourceIdentifiersInjective namesDistinct
      (loweringIdentifiers destinationBindingLookup)
      (loweringIdentifiers read.sourceBindingLookup)
  exact {
    sourceName := read.sourceName
    sourceSurfaceType := read.sourceSurfaceType
    sourceBinding := read.sourceBinding
    readBlock := read.readBlock
    targetValue := read.targetValue
    argumentEmission := read.argumentEmission
    sourceBindingLookup := read.sourceBindingLookup
    sourceTypeTranslation := read.sourceTypeTranslation
    sourceKind := read.sourceKind
    sourceLocalLookup := read.sourceLocalLookup
    valueRelated := read.valueRelated
    targetObjectCasted := read.targetObjectCasted
    evaluation := by
      have readEvaluation := read.evaluation
      have readLocalLookup := read.sourceLocalLookup
      generalize hreadType : read.sourceBinding.type = readType at readLocalLookup readEvaluation ⊢
      cases readType
      case array element length attributes =>
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
            readLocalLookup readEvaluation
      all_goals
        simp only [ToClight.localExpr, read.sourceKind,
          ToClight.decayArray, Clight.Expr.typeOf, hreadType]
          at readEvaluation ⊢
        exact
          ClightSemantics.EvalExpr.local_variable_preserved_by_assignment
            boundary.assignmentSeparation localBlocksInjective
            destinationLocalLookup readLocalLookup identifiersDistinct
            assignment readEvaluation
  }

/--
Read back the source parameter from the exact generated local written by one
jump assignment.
-/
noncomputable def ofParameterAssignment
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {sourceState : Runtime.State}
    {memory memory' : model.Memory}
    {parameter : Param .impure}
    {sourceValue : Runtime.Value}
    (assignment :
      JumpParameterAssignment refinement directContext
        loweringState targetLocals targetTemps sourceState memory memory'
        parameter sourceValue) :
    CapturedLocalRead refinement directContext loweringState targetLocals
      targetTemps memory' parameter.fvarId sourceValue := by
  have decay :
      ToClight.decayArray
          (ToClight.localExpr assignment.generatedLocal.binding) =
        ToClight.localExpr assignment.generatedLocal.binding :=
    generatedLocal_decay_of_impureType assignment.generatedLocal
      assignment.typeEmission
  exact {
    sourceName := assignment.destinationName
    sourceSurfaceType := assignment.destinationSurfaceType
    sourceBinding := assignment.generatedLocal.binding
    readBlock := assignment.block
    targetValue := assignment.converted
    argumentEmission := assignment.parameterLocalEmission
    sourceBindingLookup := assignment.generatedLocal.resolves
    sourceTypeTranslation := assignment.generatedLocal.typeTranslation
    sourceKind := assignment.generatedLocal.kind
    sourceLocalLookup := assignment.localLookup
    valueRelated := assignment.convertedRelated
    targetObjectCasted := fun _ => assignment.convertedCasted
    evaluation := by
      rw [decay]
      simpa [ToClight.localExpr, assignment.generatedLocal.kind] using
        ClightSemantics.EvalExpr.lvalue
          (ClightSemantics.EvalLValue.local assignment.localLookup)
          (assignment.readback assignment.assignment)
  }

end CapturedLocalRead

/--
One exact generated parameter store transports the complete recursive
source-local read boundary to the concrete source state after `State.write`.
-/
noncomputable def JumpCapturedReadBoundary.afterParameterAssignment
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {refinement :
      JumpRuntimeRefinement (Runtime.model primitives) model clightContext}
    {directContext : Direct.Context}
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
      JumpCapturedReadBoundary refinement directContext loweringState
        targetLocals targetTemps memory sourceState)
    (assignment :
      JumpParameterAssignment refinement directContext
        loweringState targetLocals targetTemps sourceState memory memory'
        parameter sourceValue) :
    JumpCapturedReadBoundary refinement directContext loweringState
      targetLocals targetTemps memory'
      (sourceState.write parameter.fvarId sourceValue) where
  capture := by
    intro argumentId argumentValue argumentRead
    change Runtime.Value at argumentValue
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
    · have name_ne :
          argumentId.name ≠ parameter.fvarId.name := by
        intro name_eq
        apply identifier_eq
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
      let read := reads.capture priorRead
      have emittedNamesDistinct :
          assignment.destinationName ≠ read.sourceName :=
        assignment.localNamesInjective assignment.parameterLocalEmission
          read.argumentEmission (Ne.symm identifier_eq)
      exact
        LeanCodegen.EmitC.Simulation.CapturedLocalRead.preservedByDistinctAssignment
          read boundary emittedNamesDistinct
          assignment.loweringIdentifiers
          assignment.generatedLocal.resolves
          assignment.localBlocksInjective assignment.localLookup
          assignment.assignment

end LeanCodegen.EmitC.Simulation
