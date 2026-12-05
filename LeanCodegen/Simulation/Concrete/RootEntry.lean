/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Impure.Layout
import LeanCodegen.Simulation.Concrete.HeapImage
import LeanCodegen.Simulation.Concrete.Root

/-!
# World-indexed roots at a function entry

`AllocationRootRuntimeInvariant` is the state the world-indexed body
proofs start from. `AllocationRootRuntimeInvariant.ofFunctionEntry`
builds it at the entry of a generated function whose source join environment
is empty, from a state relation at the entry: with no join point in scope the
lexical entry is assembled from the function's parameters alone.
`AllocationRootRuntimeInvariant.ofFunctionEntryAt` anchors the lexical
entries at the function's parameters and body (`LexicalSpine.root`), which the
jumps of a body with join points need; `ofFunctionEntry` forgets the anchor.
The remaining inputs are the facts that depend on the function and its
arguments: readiness of the body, the checked binding of each parameter, and
the read of each source parameter from its generated local.

For a function with one `Option UInt32` object argument, `objectSource` and
`objectArgument` give the source and C argument for every `o`: `none` is the
boxed scalar `lean_box(0)`, and `some n` is a constructor with tag 1 whose
only field is `lean_box(n)`, at source address 0 and in a fresh block. The
block is the memory `lean_alloc_ctor(1, 1, 0)` produces on the
`LEAN_MIMALLOC` runtime with the allocator modeled by CompCert's `malloc`
(`exists_objectArgument_allocation`): 16 bytes after the size word, the
reference count 1 at offset 0 and the header word `0x01010010` (`m_tag = 1`,
`m_other = 1`, `m_cs_sz = 16`) at offset 4, with the field at offset 8. Both
are those of the heap image `objectImage o` (`objectSource_eq`,
`objectArgument_eq`), so `GeneratedFunctionStateRelation.ofSingleObject`,
which relates them at the entry of the function in some world for every `o`
and every initial memory, is an instance of
`GeneratedFunctionStateRelation.ofHeapImage`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/-! ## One borrowed object argument -/

/--
The source state and value of an `Option UInt32` argument before the call.
`none` is the boxed scalar `.tagged 0`, with an empty heap. `some n` is a
constructor with tag 1 at address 0 whose only field is the boxed `n`,
`.tagged n.toNat`.
-/
def objectSource : Option UInt32 → LeanCodegen.Runtime.State × SourceValue
  | none => (LeanCodegen.Runtime.State.empty, .tagged 0)
  | some n =>
      LeanCodegen.Runtime.State.empty.allocateConstructor someInfo
        [.tagged n.toNat]

/-- The source state of an `Option UInt32` argument binds no local. -/
theorem objectSource_locals (o : Option UInt32) (fvarId : FVarId) :
    (objectSource o).1.locals fvarId = none := by
  cases o <;> rfl

/-- `lean_alloc_ctor(1, 1, 0)` for `Option.some` requests `sz = 16` bytes. -/
theorem optionSome_allocationBytes : constructorAllocationBytes 1 0 0 = 16 :=
  rfl

/-- `Option.some` occupies `sz1 = lean_align(16, 8) = 16` bytes. -/
theorem optionSome_blockBytes : constructorBlockBytes 1 0 0 = 16 :=
  rfl

/-- After `lean_alloc_small_object(16)`, the carrier at offset 4 is `0x00000010`. -/
theorem optionSome_sizeField :
    sizeFieldCarrier (constructorBlockBytes 1 0 0) = 0x00000010 := by
  rw [optionSome_blockBytes]
  decide

/--
The header word of `Option.some` is `0x01010010`: `m_tag = 1`, `m_other = 1`,
and `m_cs_sz = 16`.
-/
theorem optionSome_header :
    packedConstructorHeader 1 1 (constructorBlockBytes 1 0 0) = 0x01010010 := by
  rw [optionSome_blockBytes]
  decide

/--
The memory and C value of an `Option UInt32` argument built from
`initialMemory`. `none` leaves the memory unchanged and is `lean_box(0)`, the
word 1. `some n` is the memory of `lean_alloc_ctor(1, 1, 0)` followed by the
store of `lean_box(n)`: a fresh `malloc` block of 16 bytes
(`Memory.State.malloc`: bounds `[-8, 16)`, the size word 16 at `-8`;
`sz = sz1 = 16`, so there is no last-word store), the carrier `0x00000010` (`m_cs_sz = 16`) stored at
offset 4 by `lean_alloc_small_object`, the reference count 1 at offset 0, the
header word `0x01010010` (`m_tag = 1`, `m_other = 1`, `m_cs_sz = 16`) at
offset 4, and `lean_box(n)` in the object field at offset 8. The value points
at offset 0 of the block.
-/
def objectArgument (initialMemory : Memory.State) :
    Option UInt32 → Memory.State × Value
  | none => (initialMemory, .long 1)
  | some n =>
      let block := initialMemory.nextBlock
      let allocated := (initialMemory.malloc 16).getD initialMemory
      let sized :=
        (allocated.store .int32 block 4 (.int 0x00000010)).getD allocated
      let counted :=
        (sized.store .int32 block 0 (.int Word32.one)).getD sized
      let headed :=
        (counted.store .int32 block 4 (.int 0x01010010)).getD counted
      ((headed.store .int64 block 8 (.long (taggedWord n.toNat))).getD headed,
        .pointer block Offset.zero)

/--
The `some n` argument memory is a `lean_alloc_ctor` transition for tag 1 with
one object field, followed by the store of `lean_box(n)` in that field.
-/
theorem exists_objectArgument_allocation
    (initialMemory : Memory.State) (n : UInt32) :
    ∃ allocatedMemory,
      ConstructorAllocationMemory initialMemory allocatedMemory 1 1 0 0 ∧
        allocatedMemory.store .int64 initialMemory.nextBlock 8
            (.long (taggedWord n.toNat)) =
          some (objectArgument initialMemory (some n)).1 := by
  obtain ⟨allocatedMemory, transition⟩ :=
    ConstructorAllocationMemory.exists_transition initialMemory 1 1 0 0
  obtain ⟨blockMemory, referenceCountMemory, allocated, referenceCountStore,
    headerStore⟩ := transition.exists_stores
  have writable := transition.objectFieldWritable 0 (by decide)
  obtain ⟨storedMemory, store⟩ :=
    allocatedMemory.store_exists_of_validAccess .int64 initialMemory.nextBlock
      (Int.ofNat (8 + 8 * 0)) (.long (taggedWord n.toNat)) writable
  have store' :
      allocatedMemory.store .int64 initialMemory.nextBlock 8
          (.long (taggedWord n.toNat)) =
        some storedMemory := store
  have sized :
      ((initialMemory.malloc 16).getD initialMemory).store .int32
          initialMemory.nextBlock 4 (.int 0x00000010) =
        some blockMemory := by
    rw [constructorBlockMemory_of_aligned initialMemory
      (optionSome_blockBytes.trans optionSome_allocationBytes.symm)]
      at allocated
    obtain ⟨mallocMemory, mallocEquation, sizedStore⟩ :=
      Option.bind_eq_some_iff.mp allocated
    rw [← optionSome_sizeField, optionSome_blockBytes,
      ← optionSome_allocationBytes, mallocEquation, Option.getD_some]
    exact sizedStore
  rw [optionSome_header] at headerStore
  refine ⟨allocatedMemory, transition, ?_⟩
  rw [store']
  simp only [objectArgument, sized, Option.getD_some, referenceCountStore,
    headerStore, store']

/--
The heap image and argument of `o`: `none` is the empty image and
`lean_box(0)`; `some n` is the image of one object with tag 1 whose only field
is `lean_box(n)`, and a reference to that object.
-/
def objectImage : Option UInt32 → HeapImage × ImageValue
  | none => ([], .tagged 0)
  | some n => ([⟨1, [.tagged n.toNat]⟩], .ref 0)

/-- The image of `o` and its argument are well-formed. -/
theorem objectImage_wellFormed (o : Option UInt32) :
    (objectImage o).1.WellFormed ∧
      (objectImage o).2.WellFormed (objectImage o).1.length := by
  cases o with
  | none =>
      simp [objectImage, HeapImage.WellFormed, HeapImage.WellFormedFrom,
        ImageValue.WellFormed, LeanCodegen.Runtime.smallNatBound,
        LeanCodegen.RuntimeLimits.lean64]
  | some n =>
      have bound := n.toNat_lt
      simp [objectImage, HeapImage.WellFormed, HeapImage.WellFormedFrom,
        ConstructorImage.WellFormed, ImageValue.WellFormed,
        LeanCodegen.Runtime.smallNatBound,
        LeanCodegen.RuntimeLimits.lean64] <;>
        omega

/-- The source state and value of `o` are those of its image. -/
theorem objectSource_eq (o : Option UInt32) :
    objectSource o = ((objectImage o).1.source, (objectImage o).2.source) := by
  cases o <;> rfl

/-- The memory and C value of `o` are those of its image. -/
theorem objectArgument_eq (initialMemory : Memory.State) (o : Option UInt32) :
    objectArgument initialMemory o =
      (((objectImage o).1.target initialMemory).1,
        (objectImage o).2.target ((objectImage o).1.target initialMemory).2) := by
  cases o with
  | none => rfl
  | some n =>
      obtain ⟨allocatedMemory, transition, store⟩ :=
        exists_objectArgument_allocation initialMemory n
      have allocate_eq :
          ConstructorImage.allocate ⟨1, [.tagged n.toNat]⟩ initialMemory =
            allocatedMemory :=
        (ConstructorImage.allocate_transition _ initialMemory).unique
          transition
      have memory_eq :
          ((objectImage (some n)).1.target initialMemory).1 =
            (objectArgument initialMemory (some n)).1 := by
        show
          ((ConstructorImage.allocate ⟨1, [.tagged n.toNat]⟩
                initialMemory).store .int64 initialMemory.nextBlock 8
              (.long (taggedWord n.toNat))).getD
            (ConstructorImage.allocate ⟨1, [.tagged n.toNat]⟩
              initialMemory) = _
        rw [allocate_eq, store]
        rfl
      exact Prod.ext memory_eq.symm rfl

/--
At the entry of a generated function called on the argument memory of
`o : Option UInt32`, every source state with the heap and frontier of the
source argument state of `o` is related to the entry memory in some world, and
the source argument value is represented there by the C argument value. The
statement holds for every `o` and every initial memory.
-/
theorem GeneratedFunctionStateRelation.ofSingleObject
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    (ids : ProjectionHeaderClight.Identifiers)
    {function : Clight.Function}
    {arguments : List Value}
    {initialMemory finalMemory : Memory.State}
    {locals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {temps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    (o : Option UInt32)
    {source : LeanCodegen.Runtime.State}
    (heap_eq : source.heap = (objectSource o).1.heap)
    (next_eq : source.next = (objectSource o).1.next)
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel program runtime)
        (allocator program runtime) function arguments
        (objectArgument initialMemory o).1 locals temps finalMemory) :
    ∃ allocation,
      GeneratedFunctionStateRelation ids program.composites locals allocation
          source finalMemory ∧
        allocation.ValueRelation (objectSource o).2
          (objectArgument initialMemory o).2 := by
  rw [objectSource_eq] at heap_eq next_eq ⊢
  rw [objectArgument_eq] at entry ⊢
  obtain ⟨allocation, relation, values⟩ :=
    GeneratedFunctionStateRelation.ofHeapImage ids (objectImage o).1
      (objectImage_wellFormed o).1 heap_eq next_eq entry
  exact ⟨allocation, relation, values _ (objectImage_wellFormed o).2⟩

/-! ## The root invariant -/

/--
The root runtime invariant at the entry of a generated function whose source
join environment is empty, with lexical entries anchored at the function's
parameters and body `root`. The lexical entry is the empty one extended by
the parameters of `root`, at the start of the spine of `root`.
-/
theorem AllocationRootRuntimeInvariant.ofFunctionEntryAt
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
    {targetMemory : Memory.State}
    {sourceState : Runtime.State}
    (root : LexicalRoot)
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState targetMemory)
    (globals : GlobalInfo)
    (globalsCovered : Readiness.ContextCoversGlobals directContext globals)
    (ready :
      CodeReady globals RuntimeLimits.lean64
        (Scope.empty.addParams root.parameters) root.body)
    (origins :
      ParameterVariableData
        (LocalBindingOrigin directContext LP64ClightContext.context
          loweringState)
        root.parameters)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext
        (Scope.empty.addParams root.parameters) loweringState targetLocals
        targetTemps allocation targetMemory sourceState)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function loweringState
        targetLocals) :
    AllocationRootRuntimeInvariant program runtime projectionIds
      directContext function loweringState targetLocals targetTemps allocation
      targetMemory JoinEnv.empty sourceState root.body (some root) where
  state := state
  lexicalResources :=
    ⟨{
      globals := globals
      globalsCovered := globalsCovered
      limits := RuntimeLimits.lean64
      limits_eq_lean64 := rfl
      scope := Scope.empty.addParams root.parameters
      lexicalJoins := JoinEnv.empty
      ready := ready
      history := JoinHistory.empty.addParams root.parameters
      spine := .root root
      localOrigins := VariableHistory.empty.addParams origins
      joinsAgree :=
        JoinEnv.AgreesOnLexicalJoins.refl _ _
      joinReadiness :=
        (LexicalJoinReadiness.empty _ _ _).addParams root.parameters
      scalarJoinReadiness :=
        ScalarJoinReadiness.empty.addParams root.parameters
      returnJoinReadiness :=
        (ReturnJoinReadiness.empty _ _).addParams root.parameters
      joinLocals :=
        (LexicalJoinParameterLocals.empty _ _).addParams root.parameters
      capturedReads := reads }⟩
  localEntry := localEntry

/--
The root runtime invariant at the entry of a generated function whose source
join environment is empty. The lexical entry is the empty one extended by the
function's parameters, unanchored: `ofFunctionEntryAt` at the root of
`parameters` and `code`, with the spine forgotten.
-/
theorem AllocationRootRuntimeInvariant.ofFunctionEntry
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
    {targetMemory : Memory.State}
    {sourceState : Runtime.State}
    {code : Code .impure}
    (parameters : List (Param .impure))
    (state :
      GeneratedFunctionStateRelation projectionIds program.composites
        targetLocals allocation sourceState targetMemory)
    (globals : GlobalInfo)
    (globalsCovered : Readiness.ContextCoversGlobals directContext globals)
    (ready :
      CodeReady globals RuntimeLimits.lean64
        (Scope.empty.addParams parameters) code)
    (origins :
      ParameterVariableData
        (LocalBindingOrigin directContext LP64ClightContext.context
          loweringState)
        parameters)
    (reads :
      ScopedCapturedReadBoundary program runtime directContext
        (Scope.empty.addParams parameters) loweringState targetLocals
        targetTemps allocation targetMemory sourceState)
    (localEntry :
      JumpLocalEntry (clightModel program runtime)
        LP64ClightContext.context directContext function loweringState
        targetLocals) :
    AllocationRootRuntimeInvariant program runtime projectionIds
      directContext function loweringState targetLocals targetTemps allocation
      targetMemory JoinEnv.empty sourceState code := by
  obtain ⟨_, ⟨resources⟩, _⟩ :=
    AllocationRootRuntimeInvariant.ofFunctionEntryAt ⟨parameters, code⟩
      state globals globalsCovered ready origins reads localEntry
  exact ⟨state, ⟨{ resources with spine := .unanchored }⟩, localEntry⟩

end LeanCodegen.CompCert.V318.Concrete.Runtime
