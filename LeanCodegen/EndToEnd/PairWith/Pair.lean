/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.PairWith.Application
import LeanCodegen.Simulation.Concrete.Main.Terminal

/-!
# The closed run of `pair`

`pair x y := (x, y)` of `EndToEnd.PairWith` is emitted as
`r = lean_alloc_ctor(0, 2, 0); lean_ctor_set(r, 0, x); lean_ctor_set(r, 1, y); return r;`. Its
lowered Clight function `pairLowered.function` is `pairFunction` (`pairLowered_function`, by the
kernel): two object-pointer parameters, one object-pointer local for the result, one temporary for
the result of the allocation, and the body
`L: { { { skip; t = lean_alloc_ctor(0, 2, 0); } r = t; }
  { { skip; lean_ctor_set(r, 0, x); } { { skip; lean_ctor_set(r, 1, y); } { skip; return r; } } } }`.

* `pair_steps`: in the concrete model over `dispatcher checked`, from the calling state on two
  object-pointer values in any memory, `pair` returns a pointer to a block that is fresh relative
  to the calling memory to every continuation, with only empty traces, in a memory that preserves
  every block of the calling memory.
-/

namespace LeanCodegen.EndToEnd.PairWith

open Lean
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement

/-! ## The lowered function -/

/-- The identifier of the first parameter of `pair`'s C function, `x`. -/
def pairFirstParameter : Clight.Ident :=
  match pairLowered.function.parameters with
  | (first, _) :: _ => first
  | [] => .one

/-- The identifier of the second parameter of `pair`'s C function, `y`. -/
def pairSecondParameter : Clight.Ident :=
  match pairLowered.function.parameters with
  | _ :: (second, _) :: _ => second
  | _ => .one

/-- The identifier of the local of `pair`'s C function that holds the constructor object. -/
def pairResultLocal : Clight.Ident :=
  match pairLowered.function.variables with
  | (result, _) :: _ => result
  | [] => .one

/-- The identifier of the temporary of `pair`'s C function that receives the allocation. -/
def pairTemporary : Clight.Ident :=
  match pairLowered.function.temporaries with
  | (temporary, _) :: _ => temporary
  | [] => .one

/-- The label of the body of `pair`'s C function. -/
def pairLabel : Clight.Ident :=
  match pairLowered.function.body with
  | .label label _ => label
  | _ => .one

/-- The CompCert identifier of `lean_alloc_ctor` in the LP64 context. -/
def allocCtorIdentifier : Clight.Ident :=
  (clightContext.identifier "lean_alloc_ctor").getD .one

/-- The CompCert identifier of `lean_ctor_set` in the LP64 context. -/
def ctorSetIdentifier : Clight.Ident :=
  (clightContext.identifier "lean_ctor_set").getD .one

/-- The setter statement `skip; lean_ctor_set(r, index, argument);` of `pair`'s C function. -/
def pairSetter (index : Nat) (argument : Clight.Ident) : Clight.Statement :=
  .sequence .skip
    (.call none (.variable ctorSetIdentifier (Clight1.ObjectSet.setterFunctionType clightContext))
      [.variable pairResultLocal (RuntimeHeaderClight.objectPointerType clightContext),
        emittedNatLiteralClightExpr clightContext index,
        .variable argument (RuntimeHeaderClight.objectPointerType clightContext)])

/--
`pair`'s C function: `lean_object * pair(lean_object * x, lean_object * y)` with the local `r` and
the temporary `t`, whose body allocates the constructor object of `Prod.mk` (tag 0, two object
fields, no scalars), stores `x` and `y` in its two fields and returns it.
-/
def pairFunction : Clight.Function where
  returnType := RuntimeHeaderClight.objectPointerType clightContext
  callingConvention := Clight.defaultCallingConvention
  parameters :=
    [(pairFirstParameter, RuntimeHeaderClight.objectPointerType clightContext),
      (pairSecondParameter, RuntimeHeaderClight.objectPointerType clightContext)]
  variables := [(pairResultLocal, RuntimeHeaderClight.objectPointerType clightContext)]
  temporaries := [(pairTemporary, RuntimeHeaderClight.objectPointerType clightContext)]
  body :=
    .label pairLabel
      (.sequence
        (.sequence
          (.sequence .skip
            (.call (some pairTemporary)
              (.variable allocCtorIdentifier (ConstructorAllocation.functionType clightContext))
              [emittedNatLiteralClightExpr clightContext 0,
                emittedNatLiteralClightExpr clightContext 2,
                ConstructorAllocation.clightScalarSizeExpression clightContext 0 0]))
          (.assign (.variable pairResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
            (.tempVariable pairTemporary (RuntimeHeaderClight.objectPointerType clightContext))))
        (.sequence (pairSetter 0 pairFirstParameter)
          (.sequence (pairSetter 1 pairSecondParameter)
            (.sequence .skip
              (.return (some (.variable pairResultLocal
                (RuntimeHeaderClight.objectPointerType clightContext))))))))

/-- The lowering of `pair` is `pairFunction`. -/
theorem pairLowered_function : pairLowered.function = pairFunction := by
  kernel_rfl

/-- The parameters and the local of `pairFunction` have distinct identifiers. -/
theorem pairFunction_namesNodup :
    ((pairFunction.parameters ++ pairFunction.variables).map Prod.fst).Nodup := by
  decide +kernel

/-- `lean_alloc_ctor` is neither a parameter nor the local of `pairFunction`. -/
theorem allocCtorIdentifier_not_mem :
    allocCtorIdentifier ∉ (pairFunction.parameters ++ pairFunction.variables).map Prod.fst := by
  decide +kernel

/-- `lean_ctor_set` is neither a parameter nor the local of `pairFunction`. -/
theorem ctorSetIdentifier_not_mem :
    ctorSetIdentifier ∉ (pairFunction.parameters ++ pairFunction.variables).map Prod.fst := by
  decide +kernel

/-- `allocCtorIdentifier` is the identifier of `lean_alloc_ctor` in the LP64 context. -/
theorem allocCtorIdentifier_eq :
    clightContext.identifier "lean_alloc_ctor" = some allocCtorIdentifier := by
  kernel_rfl

/-- `ctorSetIdentifier` is the identifier of `lean_ctor_set` in the LP64 context. -/
theorem ctorSetIdentifier_eq :
    clightContext.identifier "lean_ctor_set" = some ctorSetIdentifier := by
  kernel_rfl

/-- The first parameter of `pairFunction` is not its local. -/
theorem pairFirstParameter_ne : pairFirstParameter ≠ pairResultLocal := by
  decide +kernel

/-- The second parameter of `pairFunction` is not its local. -/
theorem pairSecondParameter_ne : pairSecondParameter ≠ pairResultLocal := by
  decide +kernel

/-! ## The run -/

/--
The run of `pair`'s C function in the concrete model over `dispatcher checked`, on two
object-pointer values `first` and `second` (`CastedValue`) in the memory `memory`: there are a
block `block` that is not valid in `memory` and a memory `finalMemory` that preserves every block of
`memory`, such that from the calling state of `pairLowered.function` on `[first, second]` in
`memory`, under any continuation, the function returns `.pointer block 0` in `finalMemory` with
only empty traces, and fields 0 and 1 of the object at `block` in `finalMemory` (the object-pointer
dereferences at `constructorObjectFieldOffset 0` and `1`) are `first` and `second`. The block is
the constructor object that `lean_alloc_ctor(0, 2, 0)` allocates after the entry, whose fields
`lean_ctor_set` sets.
-/
theorem pair_steps (memory : Memory.State) {first second : Value}
    (firstCasted :
      ClightSemantics.CastedValue (clightModel checked (dispatcher checked))
        (RuntimeHeaderClight.objectPointerType clightContext) first)
    (secondCasted :
      ClightSemantics.CastedValue (clightModel checked (dispatcher checked))
        (RuntimeHeaderClight.objectPointerType clightContext) second) :
    ∃ (block : Block) (finalMemory : Memory.State),
      ¬ memory.validBlock block ∧
      memory.PreservesExistingBlocks finalMemory ∧
      Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) finalMemory block
        (Layout.constructorObjectFieldOffset 0) .full first ∧
      Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) finalMemory block
        (Layout.constructorObjectFieldOffset 1) .full second ∧
      ∀ continuation : ClightSemantics.Continuation (clightModel checked (dispatcher checked)),
        ∃ traces : List (clightModel checked (dispatcher checked)).Trace,
          ClightSemantics.Steps (clightModel checked (dispatcher checked))
              (ClightSemantics.FunctionEntry1 (clightModel checked (dispatcher checked))
                (allocator checked (dispatcher checked)))
              (.calling (.internal pairLowered.function) [first, second] continuation memory)
              traces
              (.returning (.pointer block Offset.zero) continuation.callContinuation
                finalMemory) ∧
            ∀ trace ∈ traces, trace = (dispatcher checked).emptyTrace := by
  obtain ⟨objectSetIds, initialization⟩ :=
    Clight1.RuntimeHeader.initializationBoundaryCertificate_of_build clightContext []
      Config.lp64Facts.header Config.lp64Facts.header_eq
  let setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate clightContext Config.lp64Facts.header :=
    ⟨objectSetIds, initialization⟩
  let allocationHeader :
      ConstructorAllocation.HeaderBoundaryCertificate clightContext Config.lp64Facts.header
        objectSetIds :=
    ⟨initialization.allocCtorIdentifier_eq, initialization.allocCtorMember⟩
  have allocIdentifier : objectSetIds.allocCtor = allocCtorIdentifier :=
    Option.some.inj (initialization.allocCtorIdentifier_eq.symm.trans allocCtorIdentifier_eq)
  have setIdentifier : setterHeader.setterIdentifier = ctorSetIdentifier :=
    Option.some.inj (initialization.ctorSetIdentifier_eq.symm.trans ctorSetIdentifier_eq)
  rw [pairLowered_function]
  obtain ⟨locals, temps, entryMemory, entry⟩ :=
    functionEntry_nonempty checked (dispatcher checked) pairFunction [first, second] memory
      pairFunction_namesNodup
      (by
        intro parameter member
        simp only [pairFunction, List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> exact .pointer _ _)
      rfl
  have entryPreservation : memory.PreservesExistingBlocks entryMemory :=
    Memory.functionEntry_preservesExistingBlocks checked (dispatcher checked) entry
  have blocksInjective : locals.BlocksInjective :=
    functionEntryLocalBlocksInjective checked (dispatcher checked) entry
  obtain ⟨firstBlock, firstLookup, firstDereference⟩ :=
    entry.parameterDereference (assignmentSeparation checked (dispatcher checked))
      blocksInjective (.head _ _)
      ((byValueAssignment checked (dispatcher checked)).byValueReadback (.pointer _ _)
        firstCasted)
  obtain ⟨secondBlock, secondLookup, secondDereference⟩ :=
    entry.parameterDereference (assignmentSeparation checked (dispatcher checked))
      blocksInjective (.tail _ _ _ (.head _ _))
      ((byValueAssignment checked (dispatcher checked)).byValueReadback (.pointer _ _)
        secondCasted)
  obtain ⟨resultBlock, resultLookup⟩ :=
    entry.variableLookup (identifier := pairResultLocal)
      (type := RuntimeHeaderClight.objectPointerType clightContext) (List.mem_singleton_self _)
  have allocation :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel checked (dispatcher checked))
        pairFunction locals :=
    ⟨_, _, _, _, _, entry⟩
  have entryInvariant :=
    Memory.functionEntry_localAllocationInvariant checked (dispatcher checked) entry
  have localFresh :
      ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
        ¬ memory.validBlock localBlock := by
    intro identifier localBlock type lookup
    exact Memory.functionEntry_blocksOfLocalsFresh checked (dispatcher checked) entry
      (localBlock, 0, _)
      (List.mem_map.mpr ⟨(identifier, (localBlock, type)),
        (locals.elementsLookup identifier (localBlock, type)).mpr lookup, rfl⟩)
  -- The constructor block.
  let block := entryMemory.nextBlock
  have blockFresh : ¬ entryMemory.validBlock block := by
    simp [block, Memory.State.validBlock]
  have blockFreshEarly : ¬ memory.validBlock block := fun valid =>
    blockFresh (Nat.lt_of_lt_of_le valid entryPreservation.frontierMonotone)
  have localNe :
      ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
        localBlock ≠ block := by
    intro identifier localBlock type lookup same
    exact blockFresh (same ▸ entryInvariant.blockValid lookup)
  -- The call of `lean_alloc_ctor`.
  obtain ⟨allocatedMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition entryMemory 0 2 0 0
  have allocationPreservation := transition.preservesExistingBlocks
  have allocTarget :=
    ConstructorAllocationExecution.resolvedTarget_of_function_entry (temps := temps)
      (memory := entryMemory) programCertificate allocationHeader
      (checked_input ▸ Laws.globalEnvironment checked (dispatcher checked) entryMemory)
      (Laws.functionClassification checked (dispatcher checked)) allocation
      (by rw [allocIdentifier]; exact allocCtorIdentifier_not_mem)
  have allocEvaluateFunction :
      ClightSemantics.EvalExpr (clightModel checked (dispatcher checked)) locals temps
        entryMemory
        (.variable allocCtorIdentifier (ConstructorAllocation.functionType clightContext))
        allocTarget.target.functionValue := by
    rw [← allocIdentifier]
    exact allocTarget.target.evaluateFunction
  have allocFindFunction :
      (clightModel checked (dispatcher checked)).findFunction allocTarget.target.functionValue =
        some
          (.external (ConstructorAllocation.external clightContext)
            ConstructorAllocation.clightParameters
            (RuntimeHeaderClight.objectPointerType clightContext)
            Clight.defaultCallingConvention) := by
    rw [allocTarget.target.findFunction, allocTarget.calledFunction_eq,
      ConstructorAllocation.fundef_eq_external]
  obtain ⟨scalarSize⟩ :=
    constructorScalarSizeArgumentExecution checked (dispatcher checked)
      (targetLocals := locals) (targetTemps := temps) (memory := entryMemory) 0 0
  have scalarSizeValue :
      scalarSize.convertedValue = constructorScalarSizeValue 0 0 := by
    have related :=
      ConstructorAllocationExecution.ScalarSizeArgumentExecution.related
        checked (dispatcher checked) scalarSize
    unfold ConstructorScalarSizeRelation at related
    rw [emittedConstructorScalarSizeValue_eq_constructorScalarSizeValue (by decide)
      (by decide)] at related
    exact related
  have naturalCast :
      ∀ (value : Nat) (castMemory : Memory.State), value < 2 ^ 63 →
        (clightModel checked (dispatcher checked)).cast
            (emittedNatLiteralValue (clightModel checked (dispatcher checked)) clightContext
              value)
            (emittedNatLiteralClightExpr clightContext value).typeOf
            InitializationHeaderClight.uint32Type castMemory =
          some (constructorNaturalValue value) := by
    intro value castMemory fit
    rw [← emittedConstructorNaturalValue_of_lt fit]
    exact emittedConstructorNaturalCast checked (dispatcher checked) value castMemory
  have allocArguments :
      ClightSemantics.EvalExprList (clightModel checked (dispatcher checked)) locals temps
        entryMemory
        [emittedNatLiteralClightExpr clightContext 0,
          emittedNatLiteralClightExpr clightContext 2,
          ConstructorAllocation.clightScalarSizeExpression clightContext 0 0]
        ConstructorAllocation.clightParameters
        [constructorNaturalValue 0, constructorNaturalValue 2,
          constructorScalarSizeValue 0 0] := by
    rw [← scalarSizeValue]
    exact
      .cons
        (evalEmittedNatLiteral (clightModel checked (dispatcher checked)) clightContext locals
          temps entryMemory 0)
        (naturalCast 0 entryMemory (by decide)) <|
      .cons
        (evalEmittedNatLiteral (clightModel checked (dispatcher checked)) clightContext locals
          temps entryMemory 2)
        (naturalCast 2 entryMemory (by decide)) <|
      .cons scalarSize.evaluates scalarSize.cast .nil
  have allocExternal :
      (clightModel checked (dispatcher checked)).externalCall
        (ConstructorAllocation.external clightContext)
        [constructorNaturalValue 0, constructorNaturalValue 2, constructorScalarSizeValue 0 0]
        entryMemory (dispatcher checked).emptyTrace (.pointer block Offset.zero)
        allocatedMemory :=
    (dataRuntimeIncludes_dispatcher checked).constructor.call
      (.allocation (by decide) (by decide) (by decide) rfl rfl rfl rfl transition)
  -- The assignment of the result local.
  have allocatedInvariant := entryInvariant.ofPreservesExistingBlocks allocationPreservation
  have pointerCasted :
      ClightSemantics.CastedValue (clightModel checked (dispatcher checked))
        (RuntimeHeaderClight.objectPointerType clightContext) (.pointer block Offset.zero) := by
    intro _
    exact Closure.cast_objectPointer_self (Or.inl ⟨_, _, rfl⟩)
  obtain ⟨boundMemory, assignment⟩ :=
    (Memory.LocalAllocationInvariant.toStoresAvailable (program := checked)
      (runtime := dispatcher checked) allocatedInvariant).scalar
      (value := .pointer block Offset.zero) (.pointer _ _) resultLookup
  have boundInvariant :=
    Memory.LocalAllocationInvariant.assign (runtime := dispatcher checked) allocatedInvariant
      assignment
  have resultBound :
      (clightModel checked (dispatcher checked)).dereference
        (RuntimeHeaderClight.objectPointerType clightContext) boundMemory resultBlock
        (clightModel checked (dispatcher checked)).zeroOffset
        (clightModel checked (dispatcher checked)).fullBitfield (.pointer block Offset.zero) :=
    (byValueAssignment checked (dispatcher checked)).byValueReadback (.pointer _ _)
      pointerCasted assignment
  have boundAgrees :
      ∀ {identifier localBlock type}, locals identifier = some (localBlock, type) →
        identifier ≠ pairResultLocal → entryMemory.AgreesAt boundMemory localBlock := by
    intro identifier localBlock type lookup different
    exact (allocationPreservation.agrees localBlock (entryInvariant.blockValid lookup)).trans
      (Memory.assignLocation_agreesAt_of_ne
        (fun same => different (blocksInjective lookup resultLookup same)) assignment)
  -- The first setter.
  have blockAgrees : allocatedMemory.AgreesAt boundMemory block :=
    Memory.assignLocation_agreesAt_of_ne (localNe resultLookup).symm assignment
  obtain ⟨firstMemory, firstStore⟩ :=
    boundMemory.store_exists_of_validAccess .int64 block (Int.ofNat (8 + 8 * 0)) first
      (by rw [← blockAgrees.validAccess]; exact transition.objectFieldWritable 0 (by decide))
  have firstAssignment :
      Memory.assign checked.composites (ProjectionHeaderClight.objectPointerType dispatcherIds)
        boundMemory block (Layout.constructorObjectFieldOffset 0) .full first firstMemory := by
    unfold Memory.assign
    simp only [Memory.assignLocation, ProjectionHeaderClight.objectPointerType, accessMode]
    rw [Memory.State.storePointer_eq boundMemory .int64 block _ first,
      constructorObjectFieldOffset_intOfNat 0 (by decide)]
    exact firstStore
  obtain ⟨secondMemory, secondStore⟩ :=
    firstMemory.store_exists_of_validAccess .int64 block (Int.ofNat (8 + 8 * 1)) second
      (by
        rw [Memory.State.validAccess_store firstStore, ← blockAgrees.validAccess]
        exact transition.objectFieldWritable 1 (by decide))
  have secondAssignment :
      Memory.assign checked.composites (ProjectionHeaderClight.objectPointerType dispatcherIds)
        firstMemory block (Layout.constructorObjectFieldOffset 1) .full second secondMemory := by
    unfold Memory.assign
    simp only [Memory.assignLocation, ProjectionHeaderClight.objectPointerType, accessMode]
    rw [Memory.State.storePointer_eq firstMemory .int64 block _ second,
      constructorObjectFieldOffset_intOfNat 1 (by decide)]
    exact secondStore
  -- The targets of `lean_ctor_set`.
  have setterTarget :
      ∀ setterMemory : Memory.State,
        ResolvedClight1SetterTarget (clightModel checked (dispatcher checked)) locals
          (temps.set pairTemporary (.pointer block Offset.zero)) setterMemory clightContext
          setterHeader :=
    fun setterMemory =>
      resolvedClight1SetterTarget_of_function_entry programCertificate setterHeader
        (checked_input ▸ Laws.globalEnvironment checked (dispatcher checked) setterMemory)
        (Laws.functionClassification checked (dispatcher checked)) allocation
        (by rw [setIdentifier]; exact ctorSetIdentifier_not_mem)
  have setterEvaluateFunction :
      ∀ setterMemory : Memory.State,
        ClightSemantics.EvalExpr (clightModel checked (dispatcher checked)) locals
          (temps.set pairTemporary (.pointer block Offset.zero)) setterMemory
          (.variable ctorSetIdentifier (Clight1.ObjectSet.setterFunctionType clightContext))
          (setterTarget setterMemory).target.functionValue := by
    intro setterMemory
    rw [← setIdentifier]
    exact (setterTarget setterMemory).target.evaluateFunction
  have setterFindFunction :
      ∀ setterMemory : Memory.State,
        (clightModel checked (dispatcher checked)).findFunction
            (setterTarget setterMemory).target.functionValue =
          some
            (.external (Clight1.ObjectSet.setterExternal clightContext)
              (Clight1.ObjectSet.setterClightParameters clightContext) .void
              Clight.defaultCallingConvention) := by
    intro setterMemory
    rw [(setterTarget setterMemory).target.findFunction,
      (setterTarget setterMemory).calledFunction_eq]
  -- The reads of the parameters and of the result local.
  have firstBound :
      (clightModel checked (dispatcher checked)).dereference
        (RuntimeHeaderClight.objectPointerType clightContext) boundMemory firstBlock
        (clightModel checked (dispatcher checked)).zeroOffset
        (clightModel checked (dispatcher checked)).fullBitfield first := by
    exact ((boundAgrees firstLookup pairFirstParameter_ne).dereferenceLocation _ _ _).symm.trans
      firstDereference
  have secondFirst :
      (clightModel checked (dispatcher checked)).dereference
        (RuntimeHeaderClight.objectPointerType clightContext) firstMemory secondBlock
        (clightModel checked (dispatcher checked)).zeroOffset
        (clightModel checked (dispatcher checked)).fullBitfield second := by
    exact ((Memory.State.store_agreesAt_of_ne (localNe secondLookup) firstStore).dereferenceLocation
      _ _ _).symm.trans
      (((boundAgrees secondLookup pairSecondParameter_ne).dereferenceLocation _ _ _).symm.trans
        secondDereference)
  have resultFirst :
      (clightModel checked (dispatcher checked)).dereference
        (RuntimeHeaderClight.objectPointerType clightContext) firstMemory resultBlock
        (clightModel checked (dispatcher checked)).zeroOffset
        (clightModel checked (dispatcher checked)).fullBitfield (.pointer block Offset.zero) := by
    exact ((Memory.State.store_agreesAt_of_ne (localNe resultLookup) firstStore).dereferenceLocation
      _ _ _).symm.trans resultBound
  have resultSecond :
      (clightModel checked (dispatcher checked)).dereference
        (RuntimeHeaderClight.objectPointerType clightContext) secondMemory resultBlock
        (clightModel checked (dispatcher checked)).zeroOffset
        (clightModel checked (dispatcher checked)).fullBitfield (.pointer block Offset.zero) := by
    exact ((Memory.State.store_agreesAt_of_ne (localNe resultLookup) secondStore).dereferenceLocation
      _ _ _).symm.trans resultFirst
  -- The setter calls.
  have firstArguments :
      ClightSemantics.EvalExprList (clightModel checked (dispatcher checked)) locals
        (temps.set pairTemporary (.pointer block Offset.zero)) boundMemory
        [.variable pairResultLocal (RuntimeHeaderClight.objectPointerType clightContext),
          emittedNatLiteralClightExpr clightContext 0,
          .variable pairFirstParameter (RuntimeHeaderClight.objectPointerType clightContext)]
        (Clight1.ObjectSet.setterClightParameters clightContext)
        [.pointer block Offset.zero, constructorNaturalValue 0, first] :=
    .cons (.lvalue (.local resultLookup) resultBound) (pointerCasted boundMemory) <|
    .cons
      (evalEmittedNatLiteral (clightModel checked (dispatcher checked)) clightContext locals
        _ boundMemory 0)
      (naturalCast 0 boundMemory (by decide)) <|
    .cons (.lvalue (.local firstLookup) firstBound) (firstCasted boundMemory) .nil
  have secondArguments :
      ClightSemantics.EvalExprList (clightModel checked (dispatcher checked)) locals
        (temps.set pairTemporary (.pointer block Offset.zero)) firstMemory
        [.variable pairResultLocal (RuntimeHeaderClight.objectPointerType clightContext),
          emittedNatLiteralClightExpr clightContext 1,
          .variable pairSecondParameter (RuntimeHeaderClight.objectPointerType clightContext)]
        (Clight1.ObjectSet.setterClightParameters clightContext)
        [.pointer block Offset.zero, constructorNaturalValue 1, second] :=
    .cons (.lvalue (.local resultLookup) resultFirst) (pointerCasted firstMemory) <|
    .cons
      (evalEmittedNatLiteral (clightModel checked (dispatcher checked)) clightContext locals
        _ firstMemory 1)
      (naturalCast 1 firstMemory (by decide)) <|
    .cons (.lvalue (.local secondLookup) secondFirst) (secondCasted firstMemory) .nil
  have firstExternal :
      (clightModel checked (dispatcher checked)).externalCall
        (Clight1.ObjectSet.setterExternal clightContext)
        [.pointer block Offset.zero, constructorNaturalValue 0, first] boundMemory
        (dispatcher checked).emptyTrace .undefined firstMemory :=
    (dataRuntimeIncludes_dispatcher checked).constructor.call
      (.setter (by decide) rfl rfl rfl rfl firstAssignment)
  have secondExternal :
      (clightModel checked (dispatcher checked)).externalCall
        (Clight1.ObjectSet.setterExternal clightContext)
        [.pointer block Offset.zero, constructorNaturalValue 1, second] firstMemory
        (dispatcher checked).emptyTrace .undefined secondMemory :=
    (dataRuntimeIncludes_dispatcher checked).constructor.call
      (.setter (by decide) rfl rfl rfl rfl secondAssignment)
  -- The free of the locals.
  have firstInvariant :=
    boundInvariant.ofAgreesAt (Memory.State.nextBlock_store firstStore)
      (fun lookup => Memory.State.store_agreesAt_of_ne (localNe lookup) firstStore)
  have secondInvariant :=
    firstInvariant.ofAgreesAt (Memory.State.nextBlock_store secondStore)
      (fun lookup => Memory.State.store_agreesAt_of_ne (localNe lookup) secondStore)
  obtain ⟨finalMemory, freed⟩ :=
    Memory.LocalAllocationInvariant.freeLocalsExists (runtime := dispatcher checked)
      secondInvariant blocksInjective
  have finalPreservation : memory.PreservesExistingBlocks finalMemory :=
    ((((entryPreservation.trans allocationPreservation).assignLocation
      (localFresh resultLookup) assignment).store blockFreshEarly firstStore).store
      blockFreshEarly secondStore).freeList
      (fun range member =>
        Memory.functionEntry_blocksOfLocalsFresh checked (dispatcher checked) entry range member)
      freed
  -- The fields of the constructor block.
  have secondField :
      Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) secondMemory block
        (Layout.constructorObjectFieldOffset 1) .full second :=
    (byValueAssignment checked (dispatcher checked)).byValueReadbackAt (.pointer _ _)
      secondCasted (Layout.constructorObjectFieldOffset 1) secondAssignment
  have firstField :
      Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) secondMemory block
        (Layout.constructorObjectFieldOffset 0) .full first := by
    have readback :
        Memory.dereference (RuntimeHeaderClight.objectPointerType clightContext) firstMemory
          block (Layout.constructorObjectFieldOffset 0) .full first :=
      (byValueAssignment checked (dispatcher checked)).byValueReadbackAt (.pointer _ _)
        firstCasted (Layout.constructorObjectFieldOffset 0) firstAssignment
    change secondMemory.load .int64 block
        (Int.ofNat (Layout.constructorObjectFieldOffset 0).toNat) = some first
    change firstMemory.load .int64 block
        (Int.ofNat (Layout.constructorObjectFieldOffset 0).toNat) = some first at readback
    rw [Memory.State.load_store_other_same_block secondStore (by
      rw [constructorObjectFieldOffset_intOfNat 0 (by decide)]
      right
      decide)]
    exact readback
  have finalAgreement : secondMemory.AgreesAt finalMemory block :=
    Memory.State.freeList_agreesAt_of_blocks_ne
      (entryInvariant.ne_of_mem_blocksOfLocals blockFresh) freed
  refine ⟨block, finalMemory, blockFreshEarly, finalPreservation,
    (finalAgreement.dereferenceLocation _ _ _).symm.trans firstField,
    (finalAgreement.dereferenceLocation _ _ _).symm.trans secondField, ?_⟩
  intro continuation
  have assignLeft :
      ClightSemantics.EvalLValue (clightModel checked (dispatcher checked)) locals
        (temps.set pairTemporary (.pointer block Offset.zero)) allocatedMemory
        (.variable pairResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
        resultBlock (clightModel checked (dispatcher checked)).zeroOffset
        (clightModel checked (dispatcher checked)).fullBitfield :=
    .local resultLookup
  have returnEvaluation :
      ClightSemantics.EvalExpr (clightModel checked (dispatcher checked)) locals
        (temps.set pairTemporary (.pointer block Offset.zero)) secondMemory
        (.variable pairResultLocal (RuntimeHeaderClight.objectPointerType clightContext))
        (.pointer block Offset.zero) :=
    .lvalue (.local resultLookup) resultSecond
  have freeLocals :
      (clightModel checked (dispatcher checked)).freeLocals
        ((clightModel checked (dispatcher checked)).blocksOfLocals locals) secondMemory
        finalMemory :=
    freed
  have firstEvaluateFunction := setterEvaluateFunction boundMemory
  have secondEvaluateFunction := setterEvaluateFunction firstMemory
  have firstFindFunction := setterFindFunction boundMemory
  have secondFindFunction := setterFindFunction firstMemory
  have setterClassify := (setterTarget boundMemory).target.classify
  exact ⟨_, by
    clight_steps [entry, allocTarget.target.classify, allocEvaluateFunction, allocArguments,
      allocFindFunction, allocExternal, assignLeft, pointerCasted allocatedMemory, assignment,
      setterClassify, firstEvaluateFunction, firstArguments, firstFindFunction, firstExternal,
      secondEvaluateFunction, secondArguments, secondFindFunction, secondExternal,
      returnEvaluation, pointerCasted secondMemory, freeLocals], by
    intro trace member
    repeat refine (List.mem_cons.mp member).elim (fun same => same) (fun member => ?_)
    cases member⟩

end LeanCodegen.EndToEnd.PairWith
