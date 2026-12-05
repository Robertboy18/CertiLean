/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.ToClight.Literal

/-!
# Runtime refinements for constructors and jumps

The semantic obligations that refine sequential runtime operations to atomic source
transitions. `ConstructorSourceReadiness` and `ConstructorRuntimeRefinement` relate the
sequential constructor runtime ABI to one `RuntimeModel.allocCtor` transition, and
`ConstructorLetRuntimeRefinement` adds the store of the returned pointer when the
constructor is a let value bound with `RuntimeModel.write`.

`JumpRuntimeRefinement` states the obligations of one join-parameter assignment whose
source arguments were evaluated in the caller state. `JumpLocalMemoryBoundary` and
`JumpRuntimeCallMemoryBoundary` give the CompCert separation obligations for sequential
join assignments. `preserveFVarReadByDistinctAssignment` shows that an
assignment preserves a captured local read when the generated C names differ, and
`preserveLaterFVarRead` obtains that separation from whole-jump readiness.
-/

namespace LeanCodegen.EmitC.RuntimeRefinement

open LeanCodegen.CompCert.V318

open LeanCodegen.EmitC

/--
Semantic obligations for refining the sequential constructor runtime ABI to
one atomic source `RuntimeModel.allocCtor` transition.
-/
structure ConstructorSourceReadiness
    (rt : RuntimeModel)
    (ObjectValue : rt.Value → Prop)
    (info : Lean.Compiler.LCNF.CtorInfo)
    (sourceArguments : List rt.Value) : Prop where
  constructorReady :
    CtorReady RuntimeLimits.lean64 info
  arity :
    sourceArguments.length = info.size
  objectArguments :
    ∀ sourceArgument ∈ sourceArguments,
      ObjectValue sourceArgument

/--
Semantic obligations for refining the sequential constructor runtime ABI to
one atomic source `RuntimeModel.allocCtor` transition.
-/
structure ConstructorRuntimeRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) where
  StateRelation : rt.State → model.Memory → Prop
  ValueRelation : rt.Value → model.Value → Prop
  ObjectValue : rt.Value → Prop
  NaturalRelation : Nat → model.Value → Prop
  ScalarSizeRelation : Nat → Nat → model.Value → Prop
  Pending :
    rt.State → rt.Value → Lean.Compiler.LCNF.CtorInfo → List rt.Value →
      model.Value → Nat → model.Memory → Prop
  allocation :
    ∀ {info : Lean.Compiler.LCNF.CtorInfo}
      {sourceArguments : List rt.Value}
      {sourceState evaluatedState : rt.State}
      {sourceResult : rt.Value}
      {external : Clight.ExternalFunction}
      {tagValue sizeValue scalarSizeValue targetResult :
        model.Value}
      {targetMemory targetMemory' : model.Memory}
      {trace : model.Trace},
      StateRelation sourceState targetMemory →
      rt.allocCtor info sourceArguments sourceState evaluatedState
        sourceResult →
      ConstructorSourceReadiness rt ObjectValue info sourceArguments →
      NamedExternal clightContext "lean_alloc_ctor" external →
      NaturalRelation info.cidx tagValue →
      NaturalRelation info.size sizeValue →
      ScalarSizeRelation info.usize info.ssize scalarSizeValue →
      model.externalCall external
        [tagValue, sizeValue, scalarSizeValue]
        targetMemory trace targetResult targetMemory' →
      Pending evaluatedState sourceResult info sourceArguments
        targetResult 0 targetMemory'
  setter :
    ∀ {evaluatedState : rt.State}
      {sourceResult : rt.Value}
      {info : Lean.Compiler.LCNF.CtorInfo}
      {sourceArguments : List rt.Value}
      {targetResult : model.Value}
      {index : Nat}
      {sourceArgument : rt.Value}
      {indexValue targetArgument resultValue : model.Value}
      {external : Clight.ExternalFunction}
      {targetMemory targetMemory' : model.Memory}
      {trace : model.Trace},
      Pending evaluatedState sourceResult info sourceArguments
        targetResult index targetMemory →
      sourceArguments[index]? = some sourceArgument →
      ValueRelation sourceArgument targetArgument →
      NaturalRelation index indexValue →
      NamedExternal clightContext "lean_ctor_set" external →
      model.externalCall external
        [targetResult, indexValue, targetArgument]
        targetMemory trace resultValue targetMemory' →
      Pending evaluatedState sourceResult info sourceArguments
        targetResult (index + 1) targetMemory'
  stateRelation_and_valueRelation :
    ∀ {evaluatedState : rt.State}
      {sourceResult : rt.Value}
      {info : Lean.Compiler.LCNF.CtorInfo}
      {sourceArguments : List rt.Value}
      {targetResult : model.Value}
      {targetMemory : model.Memory},
      Pending evaluatedState sourceResult info sourceArguments
        targetResult sourceArguments.length targetMemory →
      StateRelation evaluatedState targetMemory ∧
        ValueRelation sourceResult targetResult

/--
Additional obligation for a constructor used as an LCNF let value. The source
binds the atomic allocation result with `RuntimeModel.write`; the generated C
stores the returned pointer through the lvalue obtained by lowering that same
binder. This relation tracks that intermediate assignment explicitly.
-/
structure ConstructorLetRuntimeRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context)
    extends ConstructorRuntimeRefinement rt model clightContext where
  TargetLocals : ClightSemantics.LocalEnvironment model
  BindingTarget : Lean.FVarId → Clight.Expr → Prop
  bind :
    ∀ {evaluatedState : rt.State}
      {sourceResult : rt.Value}
      {info : Lean.Compiler.LCNF.CtorInfo}
      {sourceArguments : List rt.Value}
      {sourceBinder : Lean.FVarId}
      {targetResult converted : model.Value}
      {clightResult : Clight.CType}
      {clightLeft : Clight.Expr}
      {result : Clight.Ident}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {callMemory allocationMemory : model.Memory}
      {block : model.Block}
      {offset : model.Offset}
      {bitfield : model.Bitfield},
      toConstructorRuntimeRefinement.Pending evaluatedState sourceResult info
          sourceArguments targetResult 0 callMemory →
      BindingTarget sourceBinder clightLeft →
      targetLocals = TargetLocals →
      ClightSemantics.EvalLValue model targetLocals
          (targetTemps.set result targetResult)
          callMemory clightLeft block offset bitfield →
      model.cast targetResult clightResult clightLeft.typeOf callMemory =
          some converted →
      model.assign clightLeft.typeOf callMemory
          block offset bitfield converted allocationMemory →
      toConstructorRuntimeRefinement.Pending
        (rt.write evaluatedState sourceBinder sourceResult)
        sourceResult info sourceArguments targetResult 0 allocationMemory

/--
Semantic obligations for one generated join-parameter assignment. Source
arguments have already been evaluated in the caller state; each C assignment
must store the related captured value and re-establish the state relation
after the corresponding source `RuntimeModel.write`.
-/
structure JumpRuntimeRefinement
    (rt : RuntimeModel)
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) where
  StateRelation : rt.State → model.Memory → Prop
  ValueRelation : rt.Value → model.Value → Prop
  TargetLocals : ClightSemantics.LocalEnvironment model
  ParameterTarget : Lean.FVarId → Clight.Expr → Prop
  bind :
    ∀ {sourceState : rt.State}
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {sourceValue : rt.Value}
      {targetValue converted : model.Value}
      {clightLeft clightRight : Clight.Expr}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {targetMemory targetMemory' : model.Memory}
      {block : model.Block}
      {offset : model.Offset}
      {bitfield : model.Bitfield},
      StateRelation sourceState targetMemory →
      ParameterTarget parameter.fvarId clightLeft →
      targetLocals = TargetLocals →
      ValueRelation sourceValue targetValue →
      ClightSemantics.EvalLValue model targetLocals targetTemps
        targetMemory clightLeft block offset bitfield →
      ClightSemantics.EvalExpr model targetLocals targetTemps
        targetMemory clightRight targetValue →
      model.cast targetValue clightRight.typeOf
          clightLeft.typeOf targetMemory =
        some converted →
      model.assign clightLeft.typeOf targetMemory
        block offset bitfield converted targetMemory' →
      StateRelation
        (rt.write sourceState parameter.fvarId sourceValue)
        targetMemory'
  bindConverted :
    ∀ {sourceState : rt.State}
      {parameter : Lean.Compiler.LCNF.Param .impure}
      {sourceValue : rt.Value}
      {converted : model.Value}
      {clightLeft : Clight.Expr}
      {targetLocals : ClightSemantics.LocalEnvironment model}
      {targetTemps : ClightSemantics.TempEnvironment model}
      {targetMemory targetMemory' : model.Memory}
      {block : model.Block}
      {offset : model.Offset}
      {bitfield : model.Bitfield},
      StateRelation sourceState targetMemory →
      ParameterTarget parameter.fvarId clightLeft →
      targetLocals = TargetLocals →
      ValueRelation sourceValue converted →
      ClightSemantics.EvalLValue model targetLocals targetTemps
        targetMemory clightLeft block offset bitfield →
      model.assign clightLeft.typeOf targetMemory
        block offset bitfield converted targetMemory' →
      StateRelation
        (rt.write sourceState parameter.fvarId sourceValue)
        targetMemory'

/--
CompCert-facing separation obligations used to justify sequential join
assignments from the exact generated identifiers.
-/
structure JumpLocalMemoryBoundary
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop where
  sourceIdentifiersInjective :
    clightContext.SourceIdentifiersInjective
  assignmentSeparation :
    ClightSemantics.AssignmentSeparation model
  boxErasedPreservesDereference :
    ∀ {external : Clight.ExternalFunction}
      {zeroValue resultValue : model.Value}
      {memory memory' : model.Memory}
      {trace : model.Trace}
      {readType : Clight.CType}
      {readBlock : model.Block}
      {readOffset : model.Offset}
      {readBitfield : model.Bitfield}
      {readValue : model.Value},
      NamedExternal clightContext "lean_box" external →
      model.externalCall external [zeroValue] memory
          trace resultValue memory' →
      model.dereference readType memory readBlock readOffset
          readBitfield readValue →
      model.dereference readType memory' readBlock readOffset
          readBitfield readValue
  boxErasedPreservesByValueLocalStores :
    ∀ {external : Clight.ExternalFunction}
      {zeroValue resultValue : model.Value}
      {memory memory' : model.Memory}
      {trace : model.Trace}
      {locals : ClightSemantics.LocalEnvironment model},
      NamedExternal clightContext "lean_box" external →
      model.externalCall external [zeroValue] memory
          trace resultValue memory' →
      ClightSemantics.ByValueLocalStoreAvailable model locals memory →
      ClightSemantics.ByValueLocalStoreAvailable model locals memory'

/--
The runtime-specific part of local-memory preservation. General assignment
separation belongs to the concrete CompCert model and is added separately.
-/
structure JumpRuntimeCallMemoryBoundary
    (model : ClightSemantics.Model)
    (clightContext : ToClight.Context) : Prop where
  sourceIdentifiersInjective :
    clightContext.SourceIdentifiersInjective
  boxErasedPreservesDereference :
    ∀ {external : Clight.ExternalFunction}
      {zeroValue resultValue : model.Value}
      {memory memory' : model.Memory}
      {trace : model.Trace}
      {readType : Clight.CType}
      {readBlock : model.Block}
      {readOffset : model.Offset}
      {readBitfield : model.Bitfield}
      {readValue : model.Value},
      NamedExternal clightContext "lean_box" external →
      model.externalCall external [zeroValue] memory
          trace resultValue memory' →
      model.dereference readType memory readBlock readOffset
          readBitfield readValue →
      model.dereference readType memory' readBlock readOffset
          readBitfield readValue
  boxErasedPreservesByValueLocalStores :
    ∀ {external : Clight.ExternalFunction}
      {zeroValue resultValue : model.Value}
      {memory memory' : model.Memory}
      {trace : model.Trace}
      {locals : ClightSemantics.LocalEnvironment model},
      NamedExternal clightContext "lean_box" external →
      model.externalCall external [zeroValue] memory
          trace resultValue memory' →
      ClightSemantics.ByValueLocalStoreAvailable model locals memory →
      ClightSemantics.ByValueLocalStoreAvailable model locals memory'

/--
A generated assignment preserves a captured local read when the exact
generated C names are distinct. The proof follows those names through Clight
atom allocation and local-block allocation.
-/
theorem preserveFVarReadByDistinctAssignment
    {model : ClightSemantics.Model}
    {clightContext : ToClight.Context}
    (boundary :
      JumpLocalMemoryBoundary model clightContext)
    {destinationName sourceName : String}
    {loweringState : ToClight.State}
    {destinationBinding sourceBinding : ToClight.LocalBinding}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {memory memory' : model.Memory}
    {assignedBlock readBlock : model.Block}
    {assignedOffset : model.Offset}
    {assignedBitfield : model.Bitfield}
    {assignedType : Clight.CType}
    {assignedValue readValue : model.Value}
    (namesDistinct :
      destinationName ≠ sourceName)
    (loweringIdentifiers :
      loweringState.SourceIdentifiersAgree clightContext)
    (destinationBindingLookup :
      ToClight.findLocal? destinationName loweringState.locals =
        some destinationBinding)
    (sourceBindingLookup :
      ToClight.findLocal? sourceName loweringState.locals =
        some sourceBinding)
    (sourceKind :
      sourceBinding.kind = .variable)
    (localBlocksInjective :
      targetLocals.BlocksInjective)
    (destinationLocalLookup :
      targetLocals destinationBinding.identifier =
        some (assignedBlock, destinationBinding.type))
    (sourceLocalLookup :
      targetLocals sourceBinding.identifier =
        some (readBlock, sourceBinding.type))
    (assignment :
      model.assign assignedType memory assignedBlock assignedOffset
        assignedBitfield assignedValue memory')
    (readEvaluation :
      ClightSemantics.EvalExpr model targetLocals targetTemps memory
        (ToClight.decayArray (ToClight.localExpr sourceBinding))
        readValue) :
    ClightSemantics.EvalExpr model targetLocals targetTemps memory'
      (ToClight.decayArray (ToClight.localExpr sourceBinding))
      readValue := by
  have identifiersDistinct :
      destinationBinding.identifier ≠ sourceBinding.identifier :=
    ToClight.Context.SourceIdentifiersInjective.identifiers_ne
      boundary.sourceIdentifiersInjective
      namesDistinct
      (loweringIdentifiers destinationBindingLookup)
      (loweringIdentifiers sourceBindingLookup)
  generalize hreadType : sourceBinding.type = readType at sourceLocalLookup readEvaluation ⊢
  cases readType
  case array element length attributes =>
    simp only [ToClight.localExpr, sourceKind, ToClight.decayArray,
      Clight.Expr.typeOf, hreadType] at readEvaluation ⊢
    exact
      ClightSemantics.EvalExpr.address_of_local_memory_irrelevant
        sourceLocalLookup readEvaluation
  all_goals
    simp only [ToClight.localExpr, sourceKind, ToClight.decayArray,
      Clight.Expr.typeOf, hreadType] at readEvaluation ⊢
    exact
      ClightSemantics.EvalExpr.local_variable_preserved_by_assignment
        boundary.assignmentSeparation localBlocksInjective
        destinationLocalLookup sourceLocalLookup identifiersDistinct
        assignment readEvaluation

universe u

end LeanCodegen.EmitC.RuntimeRefinement
