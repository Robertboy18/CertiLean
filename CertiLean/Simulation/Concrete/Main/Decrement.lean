/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Call.RefCount
public import CertiLean.Simulation.Concrete.Call.Frame
public import CertiLean.Simulation.Concrete.Main.DecRef

/-!
# The final `lean_dec_ref(res)` of generated `main`

Generated `main` ends each branch of its final result test with
`lean_dec_ref(res)` on the result object that `lean_run_main` returned and
that the caller owns. The real `lean_dec_ref` (`lean.h:741-747` of Lean 4.37)
writes the object's count or frees it, so the call cannot keep every block of
the memory. This module states what the caller may rely on instead, in the
framed-call pattern of `Memory.State.PreservesReservedBlocks`: the call runs
from every memory that keeps the object's blocks as they were when the caller
took ownership, its effect is `DecRefRuntimeLayer.Release`, and it keeps every
block outside the object's blocks, among them the caller's automatic
variables.

* `Config.decRefIncludes`: the generated-main layer keeps
  `DecRefRuntimeLayer.Includes` (`Main/DecRef.lean`) of its base: the
  `lean_dec_ref` external call has every effect `Release` allows.
* `DecRefRuntimeLayer.OwnedDecrement`: `lean_dec_ref(value)` on an object that
  a caller with the automatic variables `locals` owns at `ownedMemory`.
* `OwnedDecrement.exists_execution`: the external execution of the selected
  decrement from a memory that keeps the object's blocks, which keeps the
  caller's automatic variables; `OwnedDecrement.exists_execution_outside`
  also keeps every block outside the object's blocks.
* `OwnedDecrement.ofShared`: an object whose count is above 1, which the call
  decrements.
* `OwnedDecrement.ofLeaf`: a constructor object of count 1 whose object fields
  hold scalars, which the call frees.
* `Memory.State.AgreesAt.dereferencePreservation`: a block on which two
  memories agree keeps every C-visible dereference.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete

/-- A block on which two memories agree keeps every dereference in the concrete model. -/
theorem State.AgreesAt.dereferencePreservation
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {earlier later : State}
    {block : Block}
    (agreement : earlier.AgreesAt later block)
    (type : Clight.CType)
    (offset : Offset)
    (bitfield : Bitfield) :
    ClightSemantics.DereferencePreservation (clightModel program runtime) type block
      offset bitfield earlier later := by
  intro value read
  change
    _root_.CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation type earlier block
        offset bitfield = some value at read
  change
    _root_.CertiLean.CompCert.V318.Concrete.Memory.dereferenceLocation type later block
        offset bitfield = some value
  rw [← agreement.dereferenceLocation type offset bitfield]
  exact read

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.Runtime

/--
`lean_dec_ref(value)` on an object that a caller with the automatic variables
`locals` owns at `ownedMemory`:

* `value` points to the start of the object at `block`;
* `footprint` holds of the blocks the call reads or changes (the object and,
  when it frees the object, the objects it frees with it); they are valid in
  `ownedMemory`, and none is an automatic variable of the caller;
* the runtime's `lean_dec_ref` has every effect `Release` allows;
* from every memory that keeps the footprint as in `ownedMemory`, `Release`
  has an effect, and that effect keeps every block outside the footprint.

`ofShared` and `ofLeaf` build it for an object whose count is above 1 and for
a leaf constructor of count 1.
-/
structure OwnedDecrement
    (runtime : Runtime.Interface)
    (locals : ClightSemantics.LocalEnvironmentData Block)
    (value : Value)
    (ownedMemory : Memory.State) : Type where
  /-- The block of the object. -/
  block : Block
  /-- `value` points to the start of the object. -/
  value_eq : value = .pointer block Offset.zero
  /-- The blocks the call reads or changes. -/
  footprint : Block → Prop
  /-- The object is in the footprint. -/
  footprint_block : footprint block
  /-- The footprint is valid in `ownedMemory`. -/
  footprint_valid : ∀ other, footprint other → ownedMemory.validBlock other
  /-- No automatic variable of the caller is in the footprint. -/
  footprint_notLocal : ∀ other, footprint other → ¬ LocalBlock locals other
  /-- The runtime's `lean_dec_ref` has every effect `Release` allows. -/
  includes : Includes runtime LP64ClightContext.context
  /--
  From every memory that keeps the footprint as in `ownedMemory`, `Release`
  has an effect that keeps every block outside the footprint.
  -/
  release :
    ∀ memory, ownedMemory.PreservesReservedBlocks footprint memory →
      ∃ finalMemory, Release memory block finalMemory ∧
        memory.PreservesReservedBlocks (fun other => ¬ footprint other) finalMemory

namespace OwnedDecrement

variable {runtime : Runtime.Interface}
  {locals : ClightSemantics.LocalEnvironmentData Block}
  {value : Value} {ownedMemory : Memory.State}

/--
A memory that keeps every block of `ownedMemory` keeps the footprint of an
owned decrement.
-/
theorem owned_of_preservesExistingBlocks
    (decrement : OwnedDecrement runtime locals value ownedMemory)
    {memory : Memory.State}
    (preservation : ownedMemory.PreservesExistingBlocks memory) :
    ownedMemory.PreservesReservedBlocks decrement.footprint memory :=
  preservation.preservesReservedBlocks decrement.footprint_valid

/--
From a memory that keeps the footprint of an owned decrement, the selected
decrement `lean_dec_ref(value)` of generated `main` has an external execution
in the concrete model, and the execution keeps the caller's automatic
variables and every block outside the footprint.
-/
theorem exists_execution_outside
    {program : CheckedProgram}
    (decrement : OwnedDecrement runtime locals value ownedMemory)
    {memory : Memory.State}
    (owned : ownedMemory.PreservesReservedBlocks decrement.footprint memory) :
    ∃ execution :
        OwnershipDecrementExecution.ExternalExecution (clightModel program runtime)
          LP64ClightContext.context false none [value] memory,
      memory.PreservesReservedBlocks (LocalBlock locals) execution.finalMemory ∧
        memory.PreservesReservedBlocks (fun other => ¬ decrement.footprint other)
          execution.finalMemory := by
  obtain ⟨finalMemory, release, frame⟩ := decrement.release memory owned
  refine
    ⟨{ trace := runtime.emptyTrace
       resultValue := .undefined
       finalMemory
       externalCall := ?_ }, ?_, frame⟩
  · rw [decrement.value_eq]
    exact decrement.includes.call release
  · exact frame.mono fun other isLocal member => decrement.footprint_notLocal other member isLocal

/--
From a memory that keeps the footprint of an owned decrement, the selected
decrement `lean_dec_ref(value)` of generated `main` has an external execution
in the concrete model, and the execution keeps the caller's automatic
variables.
-/
theorem exists_execution
    {program : CheckedProgram}
    (decrement : OwnedDecrement runtime locals value ownedMemory)
    {memory : Memory.State}
    (owned : ownedMemory.PreservesReservedBlocks decrement.footprint memory) :
    ∃ execution :
        OwnershipDecrementExecution.ExternalExecution (clightModel program runtime)
          LP64ClightContext.context false none [value] memory,
      memory.PreservesReservedBlocks (LocalBlock locals) execution.finalMemory :=
  let ⟨execution, localFrame, _⟩ := decrement.exists_execution_outside (program := program) owned
  ⟨execution, localFrame⟩

/--
`lean_dec_ref` on an object whose count `rc` is above 1 and whose count field
is writable: the call stores `rc - 1`, and the footprint is the object's
block.
-/
noncomputable def ofShared
    (includes : Includes runtime LP64ClightContext.context)
    {block : Block} {rc : Int32}
    (count : DecRef.CountAt ownedMemory block Offset.zero rc)
    (above : 1 < rc)
    (writable : ownedMemory.validAccess .int32 block 0 .writable = true)
    (valid : ownedMemory.validBlock block)
    (notLocal : ¬ LocalBlock locals block) :
    OwnedDecrement runtime locals (.pointer block Offset.zero) ownedMemory where
  block
  value_eq := rfl
  footprint other := other = block
  footprint_block := rfl
  footprint_valid other member := member ▸ valid
  footprint_notLocal other member := member ▸ notLocal
  includes
  release memory owned := by
    have agreement := owned.agrees block rfl
    have count' : DecRef.CountAt memory block Offset.zero rc := by
      unfold DecRef.CountAt at count ⊢
      rw [← agreement.load]
      exact count
    obtain ⟨finalMemory, store⟩ :=
      memory.store_exists_of_validAccess .int32 block 0 (.int (rc - 1).toUInt32)
        (by rw [← agreement.validAccess]; exact writable)
    refine ⟨finalMemory, .decrement_of_lt count' above store, ?_, ?_⟩
    · rw [Memory.State.nextBlock_store store]
      exact Nat.le_refl _
    · intro other outside
      exact Memory.State.store_agreesAt_of_ne outside store

/--
`lean_dec_ref` on a constructor object of count 1 (`m_tag` at most
`LeanMaxCtorTag`), whose `m_other` object fields hold scalars: the call runs
`lean_dec_ref_cold`, whose deletion loop frees the object's block, and the
footprint is that block.
-/
noncomputable def ofLeaf
    (includes : Includes runtime LP64ClightContext.context)
    {block : Block} {tag objectFields usizeFields scalarBytes : Nat}
    (cell :
      ConstructorHeaderRelation ⟨.singleThreaded 1, tag, objectFields⟩ objectFields
        usizeFields scalarBytes ownedMemory block)
    (tagFit : tag ≤ RuntimeLimits.lean64.maxCtorTag)
    (otherFit : objectFields < 256)
    (sizeFit : (constructorBlockBytes objectFields usizeFields scalarBytes).toNat < 2 ^ 16)
    (fieldsTagged :
      ∀ index, index < objectFields →
        ∃ word : UInt64,
          ownedMemory.load .int64 block (Int.ofNat (8 + 8 * index)) = some (.long word) ∧
            word % 2 = 1)
    (valid : ownedMemory.validBlock block)
    (notLocal : ¬ LocalBlock locals block) :
    OwnedDecrement runtime locals (.pointer block Offset.zero) ownedMemory where
  block
  value_eq := rfl
  footprint other := other = block
  footprint_block := rfl
  footprint_valid other member := member ▸ valid
  footprint_notLocal other member := member ▸ notLocal
  includes
  release memory owned := by
    have agreement := owned.agrees block rfl
    have header := cell.ofAgreesAt agreement
    have count : DecRef.CountAt memory block Offset.zero 1 := by
      obtain ⟨rc, read, encodes⟩ := header.rcRead
      have one : rc = 1 :=
        encodes.unique
          (⟨by decide, by decide⟩ : RefCount.Encodes (.singleThreaded 1) 1) nofun
      subst one
      have zero_eq : Int.ofNat Offset.zero.toNat = 0 := by decide
      unfold DecRef.CountAt
      rw [zero_eq]
      exact read
    have tagRead :=
      tagRead_of_headerLoad header.headerWordRead (Nat.lt_of_le_of_lt tagFit (by decide))
    obtain ⟨finalMemory, freed, freeEquation⟩ :=
      header.storage.mallocFree_exists nofun (by
        have := Int.self_le_toNat (constructorBlockBytes objectFields usizeFields scalarBytes)
        omega)
    have drops :
        RefCountRuntimeLayer.FieldDrops block 0 objectFields memory [] memory [] :=
      RefCountRuntimeLayer.FieldDrops.of_tagged fun index below => by
        obtain ⟨word, read, odd⟩ := fieldsTagged index below
        refine ⟨word, ?_, odd⟩
        rw [Nat.zero_add, ← agreement.load]
        exact read
    refine
      ⟨finalMemory,
        .cold count (by decide) (by decide)
          (.released count (by decide)
            (.next
              (.intro tagRead tagFit (header.otherRead otherFit) (Nat.lt_trans otherFit (by decide))
                drops freed)
              .done)),
        ?_, ?_⟩
    · rw [Memory.State.nextBlock_free freeEquation]
      exact Nat.le_refl _
    · intro other outside
      exact Memory.State.free_agreesAt_of_ne outside freeEquation

end OwnedDecrement

end CertiLean.CompCert.V318.Concrete.Runtime.DecRefRuntimeLayer

namespace CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC

/-- The `lean_dec_ref` call of a configured runtime whose base has the `lean_dec_ref` rule has
every effect `Release` allows. -/
theorem Config.decRefIncludes
    {runtime : Runtime.Interface}
    {context : ToClight.Context}
    (configuration : Config runtime)
    (decRef : DecRefRuntimeLayer.Includes runtime context) :
    DecRefRuntimeLayer.Includes (configuration.runtime context) context :=
  ⟨fun release => configuration.decRef_externalCall decRef release⟩

end CertiLean.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration
