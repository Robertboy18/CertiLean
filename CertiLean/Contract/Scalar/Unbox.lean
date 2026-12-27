/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarLoad
public import CertiLean.Simulation.Contract

/-!
# The contracts of the unboxes that read an object

`UInt64`, `USize`, `Float` and `Float32` are boxed as a constructor object without object fields
that holds the number in its scalar area. `lean.h` reads it back with `lean_unbox_uint64`,
`lean_unbox_usize`, `lean_unbox_float` and `lean_unbox_float32` (lean.h:3253 to 3285), static inline
functions whose bodies are `return lean_ctor_get_<type>(o, 0);`: the load of the number at byte `8`
of the block. The LP64 header declares the four by their prototypes, so a program that calls them
calls an external. This module states their calls as contracts (`Contract.Entry`), one family over
the type.

* `ObjectUnbox type`: the calls that the contract admits. The call returns the number that the block
  holds at byte `8` and leaves the memory unchanged. At a type whose box is a tagged word there is
  no such call.
* `objectUnboxEntry type`, `objectUnboxEntries`: the registry entries at the prototypes of the header.
* `ObjectUnbox.of_boxed`, `objectUnbox_exists`: right after the helper of a box, the contract admits
  the call of the unbox on the new object, and it returns the boxed number. So each of the four
  contracts has a call, from every memory.
* `EmbeddedConstructorScalarHeapRelation.objectUnbox`: every source unbox of an object is such a
  call, when the scalar areas of the constructor objects are related to the memory.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence (ScalarBoxingType)

namespace Contract

/-- The calls of `lean_unbox_<type>(b_lean_obj_arg o)` that the contract admits, at a type whose box
is an object: `o` points to offset `0` of a block that holds the number `scalar` of the type at byte
`8`, the call returns this number, and the memory stays the same. -/
def ObjectUnbox (type : ScalarBoxingType) (arguments : List Value) (memory : Memory.State)
    (result : Value) (finalMemory : Memory.State) : Prop :=
  ∃ (block : Block) (scalar : AllocatingBoxedScalar), scalar.boxingType = type ∧
    arguments = [.pointer block Offset.zero] ∧
    memory.load scalar.memoryChunk block AllocatingBoxedScalar.payloadOffset =
      some scalar.targetValue ∧
    finalMemory = memory ∧ result = scalar.targetValue

/-- The registry entry of `lean_unbox_<type>` at its prototype in the header, with the rule
`ObjectUnbox type` at every ghost. -/
def objectUnboxEntry (type : ScalarBoxingType) : Entry where
  spec := ScalarBoxingHeaderClight.unboxSpec LP64ClightContext.context type
  rule _ := ObjectUnbox type

/-- The contracts of the four unboxes that read an object: `UInt64`, `USize`, `Float` and
`Float32`. -/
def objectUnboxEntries : List Entry :=
  [.uint64, .usize, .float, .float32].map objectUnboxEntry

/-- The contract of the unbox at the type of a boxed number is one of the four. -/
theorem objectUnboxEntry_mem (scalar : AllocatingBoxedScalar) :
    objectUnboxEntry scalar.boxingType ∈ objectUnboxEntries := by
  cases scalar <;> simp [objectUnboxEntries, AllocatingBoxedScalar.boxingType]

/-- Two calls of the contract from one memory with the same arguments return the same number. -/
theorem ObjectUnbox.result_unique {type : ScalarBoxingType} {arguments : List Value}
    {memory finalMemory otherMemory : Memory.State} {result other : Value}
    (first : ObjectUnbox type arguments memory result finalMemory)
    (second : ObjectUnbox type arguments memory other otherMemory) :
    result = other ∧ finalMemory = otherMemory := by
  obtain ⟨block, scalar, typed, rfl, load, rfl, rfl⟩ := first
  obtain ⟨_, scalar', typed', same, load', rfl, rfl⟩ := second
  injection same with same
  injection same with same
  subst same
  have chunk : scalar.memoryChunk = scalar'.memoryChunk := by
    have types := typed.trans typed'.symm
    cases scalar <;> cases scalar' <;> first | rfl | cases types
  exact ⟨Option.some.inj (load.symm.trans (chunk ▸ load')), rfl⟩

/-- **The unbox of a new box.** After the helper of the box of `scalar` has allocated its object
(`BoxedScalarAllocationMemory`), the contract admits the call of the unbox on this object, and it
returns the number of `scalar`. -/
theorem ObjectUnbox.of_boxed {memory boxedMemory : Memory.State} {scalar : AllocatingBoxedScalar}
    (boxed : BoxedScalarAllocationMemory memory boxedMemory scalar) :
    ObjectUnbox scalar.boxingType [.pointer memory.nextBlock Offset.zero] boxedMemory
      scalar.targetValue boxedMemory :=
  ⟨_, scalar, rfl, rfl, boxed.payloadRead, rfl, rfl⟩

/-- **Non-vacuity of the four contracts.** From every memory and for every number `scalar` of one of
the four types there is a memory with its box, where the contract admits the call of the unbox. -/
theorem objectUnbox_exists (memory : Memory.State) (scalar : AllocatingBoxedScalar) :
    ∃ boxedMemory, BoxedScalarAllocationMemory memory boxedMemory scalar ∧
      ObjectUnbox scalar.boxingType [.pointer memory.nextBlock Offset.zero] boxedMemory
        scalar.targetValue boxedMemory :=
  let ⟨boxedMemory, boxed⟩ := BoxedScalarAllocationMemory.exists_transition memory scalar
  ⟨boxedMemory, boxed, .of_boxed boxed⟩

end Contract

/-- **A source unbox of an object is a call of the contract.** Let the scalar areas of the
constructor objects of `source` be related to `memory` (`scalarHeap`). A little-endian unbox at
`type` of the object at `address` leaves the source state unchanged, its result is the number of a
boxed scalar of the type, and the contract admits the call of `lean_unbox_<type>` on the block of
`address`, which returns this number. It holds at the four types whose box is an object, for every
state and memory. -/
theorem EmbeddedConstructorScalarHeapRelation.objectUnbox
    {sourceNext : SourceAddress} {targetNext : Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {source evaluated : CertiLean.Runtime.State} {memory : Memory.State} {address : SourceAddress}
    {type : Lean.Expr} {result : SourceValue}
    (scalarHeap : EmbeddedConstructorScalarHeapRelation embedding source.heap memory)
    (unbox :
      CertiLean.Runtime.UnboxEvaluation .little type (.heap address) source evaluated result) :
    evaluated = source ∧ ∃ scalar : AllocatingBoxedScalar,
      scalar.boxingType.expr = type ∧ result = .scalar scalar.sourceScalar ∧
      Contract.ObjectUnbox scalar.boxingType [.pointer (embedding address) Offset.zero] memory
        scalar.targetValue memory := by
  have load : ∀ (scalar : AllocatingBoxedScalar),
      memory.load scalar.memoryChunk (embedding address) AllocatingBoxedScalar.payloadOffset =
          some scalar.targetValue →
        Contract.ObjectUnbox scalar.boxingType [.pointer (embedding address) Offset.zero] memory
          scalar.targetValue memory :=
    fun scalar read => ⟨_, scalar, rfl, rfl, read, rfl, rfl⟩
  cases unbox with
  | uint64 lookup _ payload stored =>
      exact ⟨rfl, .uint64 _, rfl, rfl, load (.uint64 _)
        (scalarHeap.scalarProjectionLoad (wordIndex := 0) (offset := 0) (fieldType := .uint64)
          (blocks := embedding) (.constructor lookup payload rfl rfl stored (by simp) (by simp)) rfl
          (by constructor) (by decide))⟩
  | usize lookup _ payload =>
      exact ⟨rfl, .usize _, rfl, rfl, load (.usize _)
        (scalarHeap.usizeProjectionLoad (index := 0)
          (.constructor lookup payload (by simp) (by simp)))⟩
  | float lookup _ payload stored =>
      exact ⟨rfl, .float _, rfl, rfl, load (.float _)
        (scalarHeap.scalarProjectionLoad (wordIndex := 0) (offset := 0) (fieldType := .float)
          (blocks := embedding) (.constructor lookup payload rfl rfl stored (by simp) (by simp)) rfl
          (by constructor) (by decide))⟩
  | float32 lookup _ payload stored =>
      exact ⟨rfl, .float32 _, rfl, rfl, load (.float32 _)
        (scalarHeap.scalarProjectionLoad (wordIndex := 0) (offset := 0) (fieldType := .float32)
          (blocks := embedding) (.constructor lookup payload rfl rfl stored (by simp) (by simp)) rfl
          (by constructor) (by decide))⟩

end CertiLean.CompCert.V318.Concrete.Runtime
