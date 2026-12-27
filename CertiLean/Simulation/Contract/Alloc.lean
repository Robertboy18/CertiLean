/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Let.PapLowering
public import CertiLean.Simulation.Refinement

/-!
# Resources of sequential object initialization

The resources shared by operations that allocate one object and then initialize its
entries with setter calls: the alignment of LCNF arguments with their evaluated source
values, the read of the generated object local, and the progress of the reads and
stores between setter calls.
-/

@[expose] public section

/-!
## Shared runtime resources for sequential object initialization

Several atomic LCNF operations become the same generated-C execution pattern:
allocate an object, bind the returned pointer, and initialize consecutive
entries with setter calls. This module contains the header-neutral resources
carried by those proofs:

* structural alignment between LCNF arguments and evaluated source values;
* an exact read of the generated object local; and
* the source/target reads and stores preserved between setter calls.

Constructor and closure modules add their own exact runtime-header calls and
semantic transitions on top of this common layer.
-/

namespace CertiLean.EmitC.SequentialObjectInitializationRuntime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- The source values paired with a list of LCNF arguments. -/
inductive ArgumentValuesAligned (rt : RuntimeModel) :
    List (Arg .impure) → List rt.Value → Prop where
  | nil :
      ArgumentValuesAligned rt [] []
  | fvar
      (argumentId : FVarId)
      (sourceValue : rt.Value)
      {arguments : List (Arg .impure)}
      {sourceValues : List rt.Value}
      (tail : ArgumentValuesAligned rt arguments sourceValues) :
      ArgumentValuesAligned rt
        (.fvar argumentId :: arguments) (sourceValue :: sourceValues)
  | erased
      {arguments : List (Arg .impure)}
      {sourceValues : List rt.Value}
      (tail : ArgumentValuesAligned rt arguments sourceValues) :
      ArgumentValuesAligned rt
        (.erased :: arguments) (rt.erased :: sourceValues)

namespace ArgumentValuesAligned

/-- Real source argument evaluation supplies exact value alignment. -/
theorem ofEvalArgs
    {rt : RuntimeModel}
    {state : rt.State}
    {arguments : List (Arg .impure)}
    {sourceValues : List rt.Value}
    (evaluation : EvalArgs rt state arguments sourceValues) :
    ArgumentValuesAligned rt arguments sourceValues := by
  induction evaluation with
  | nil =>
      exact .nil
  | cons head tail inductionHypothesis =>
      cases head with
      | erased =>
          exact .erased inductionHypothesis
      | fvar read =>
          exact .fvar _ _ inductionHypothesis

/-- Expose the exact value paired with an erased head argument. -/
theorem erasedHead
    {rt : RuntimeModel}
    {arguments : List (Arg .impure)}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (alignment :
      ArgumentValuesAligned rt
        (.erased :: arguments) (sourceValue :: sourceValues)) :
    sourceValue = rt.erased := by
  cases alignment
  rfl

/-- Drop one structurally aligned argument/value pair. -/
theorem tail
    {rt : RuntimeModel}
    {argument : Arg .impure}
    {arguments : List (Arg .impure)}
    {sourceValue : rt.Value}
    {sourceValues : List rt.Value}
    (alignment :
      ArgumentValuesAligned rt
        (argument :: arguments) (sourceValue :: sourceValues)) :
    ArgumentValuesAligned rt arguments sourceValues := by
  cases alignment with
  | fvar _ _ tail =>
      exact tail
  | erased tail =>
      exact tail

end ArgumentValuesAligned

/--
A target-only read proving that the current generated object local still
contains the raw pointer returned by its allocator.

The binding certificate may have been reconstructed at a later lowering
state. `binding_eq` pins it to the original generated let local.
-/
structure ObjectRead
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    {bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext bindingLoweringState
        surfaceType name)
    (currentLoweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory)
    (targetResult : model.Value) : Type where
  read :
    GeneratedLocalRead (clightContext := clightContext) model
      currentLoweringState targetLocals targetTemps memory
  surfaceType_eq :
    read.surfaceType = surfaceType
  name_eq :
    read.name = name
  binding_eq :
    read.binding = generatedLocal.binding
  targetType_eq :
    (ToClight.decayArray
      (ToClight.localExpr read.binding)).typeOf =
      RuntimeHeaderClight.objectPointerType clightContext
  value_eq :
    read.targetValue = targetResult
  targetCasted :
    ClightSemantics.CastedValue model
      (RuntimeHeaderClight.objectPointerType clightContext) targetResult

/--
Resources carried between generated setter calls.

The argument/value lists remain structurally aligned. Only captured-variable
entries contain reads; erased entries are represented by `Unit` and are
materialized by the exact boxing proof when reached.
-/
structure Progress
    {primitives : Runtime.Primitives}
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (refinement :
      RuntimeRefinement primitives model clightContext)
    (directContext : Direct.Context)
    {bindingLoweringState : ToClight.State}
    {surfaceType : Surface.CType}
    {name : String}
    (generatedLocal :
      GeneratedLocalBindingCertificate clightContext bindingLoweringState
        surfaceType name)
    (targetResult : model.Value)
    (scope : Scope)
    (sourceState : Runtime.State)
    (arguments : List (Arg .impure))
    (sourceArguments : List Runtime.Value)
    (loweringState : ToClight.State)
    (targetLocals : ClightSemantics.LocalEnvironment model)
    (targetTemps : ClightSemantics.TempEnvironment model)
    (memory : model.Memory) : Type where
  object :
    ObjectRead generatedLocal loweringState targetLocals targetTemps memory
      targetResult
  remainingReads :
    RemainingFVarReads
      refinement.jumpRuntime.toJumpRuntimeRefinement directContext
      loweringState targetLocals targetTemps memory arguments sourceArguments
  valuesAligned :
    ArgumentValuesAligned (Runtime.model primitives)
      arguments sourceArguments
  capturedReads :
    Nonempty
      (ScopedJumpCapturedReadBoundary
        refinement.jumpRuntime.toJumpRuntimeRefinement directContext
        scope loweringState targetLocals targetTemps memory sourceState)
  storesAvailable :
    ClightSemantics.ByValueLocalStoreAvailable model targetLocals memory

end CertiLean.EmitC.SequentialObjectInitializationRuntime
