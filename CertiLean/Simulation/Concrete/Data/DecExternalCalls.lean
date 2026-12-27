/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.DecExternal

/-! # Reference-count paths of an internal decrement with an external heap helper -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.DecRef

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.CtorReleaseHeaderClight

/-- Dependencies of the internal `lean_dec` when the unit supplies the body
of that function and leaves `lean_dec_ref` to the reference-count runtime. -/
structure ExternalHeader (program : CheckedProgram) (ids : Identifiers) : Prop where
  names : (program.input.definitions.map Prod.fst).Nodup
  scalar : (ids.isScalar, .function (isScalarFundef ids)) ∈ program.input.definitions
  helper : (ids.decRef, .function
    (GeneratedMain.Clight1Execution.RefCount.decRefExternalFundef ids
      (DecRefRuntimeLayer.external LP64ClightContext.context))) ∈ program.input.definitions
  callFresh : ids.projection.callTemporary ≠ ids.projection.objectParameter
  scalarFresh : ids.isScalar ≠ ids.projection.objectParameter
  helperFresh : ids.decRef ≠ ids.projection.objectParameter

namespace ExternalHeader

variable {program : CheckedProgram} {ids : Identifiers} {runtime : Runtime.Interface}
    {memory : Memory.State} {block : Block} {rc rc' : Int32}

/-- Run a heap decrement once the reference-count layer justifies the
effect underneath the temporary allocation of the function parameter. -/
theorem run (header : ExternalHeader program ids)
    (scalar : IsScalarRuntimeLayer.Includes runtime)
    (counts : RefCountRuntimeLayer.Includes runtime)
    {released : Memory.State} (frontier : released.nextBlock = memory.nextBlock)
    (drop : ∀ inner, memory.PreservesExistingBlocks inner →
      ∃ dropped, DecRefRuntimeLayer.Release inner block dropped ∧
        released.PreservesExistingBlocks dropped ∧ dropped.nextBlock = inner.nextBlock ∧
        ∀ other, ¬ memory.validBlock other → inner.AgreesAt dropped other) :
    PointerRun program runtime ids block memory released := by
  obtain ⟨final, ⟨⟨_, _, execution⟩⟩, frame⟩ :=
    exists_decHeapExternalExecutionWith program runtime header.names header.scalar
      header.helper header.callFresh header.scalarFresh header.helperFresh
      (block := block) (memory := memory) (fun _ => scalar.call (.heap (by decide)))
      (post := released.PreservesExistingBlocks) (fun inner kept => by
        obtain ⟨dropped, release, preserved, same, frame⟩ := drop inner kept
        refine ⟨dropped, counts.call (.heapDec (.inr rfl) release),
          ⟨by simp only [same, Nat.le_refl], frame⟩, ?_⟩
        intro ranges final fresh freed
        exact preserved.freeList (fun range member => by
          simpa only [Memory.State.validBlock, frontier] using fresh range member) freed)
  exact fun locals temps => ⟨final, ⟨execution.callee locals temps⟩, frame⟩

/-- A persistent or stopped count keeps its value and needs no write. -/
theorem retained (header : ExternalHeader program ids)
    (scalar : IsScalarRuntimeLayer.Includes runtime)
    (counts : RefCountRuntimeLayer.Includes runtime)
    (valid : memory.validBlock block) (count : CountAt memory block Offset.zero rc)
    (keep : CertiLean.Runtime.RcModel.decRef rc = some rc) :
    PointerRun program runtime ids block memory memory := by
  apply header.run scalar counts rfl
  intro inner preserved
  exact ⟨inner, .of_decRef (count.of_preservesExistingBlocks valid preserved)
    keep (.inl ⟨rfl, rfl⟩), preserved, rfl, fun _ _ => .refl _ _⟩

/-- A nonfinal decrement stores the same count as the source step.
This covers both the fast and the shared-count paths. -/
theorem stored (header : ExternalHeader program ids)
    (scalar : IsScalarRuntimeLayer.Includes runtime)
    (counts : RefCountRuntimeLayer.Includes runtime)
    (valid : memory.validBlock block) (count : CountAt memory block Offset.zero rc)
    (dec : CertiLean.Runtime.RcModel.decRef rc = some rc') (changed : rc' ≠ rc)
    {later : Memory.State}
    (write : memory.store .int32 block 0 (.int rc'.toUInt32) = some later) :
    PointerRun program runtime ids block memory later := by
  apply header.run scalar counts (Memory.State.nextBlock_store write)
  intro inner preserved
  obtain ⟨dropped, write', kept⟩ := preserved.storeExisting valid write
  exact ⟨dropped, .of_decRef (count.of_preservesExistingBlocks valid preserved)
    dec (.inr ⟨changed, write'⟩), kept, Memory.State.nextBlock_store write',
    fun _ absent => Memory.State.store_agreesAt_of_ne
      (fun same => absent (by rw [same]; exact valid)) write'⟩

/-- A final decrement uses the framed cold-release witness provided for a
big number or a constructor with kept fields. -/
theorem released (header : ExternalHeader program ids)
    (scalar : IsScalarRuntimeLayer.Includes runtime)
    (counts : RefCountRuntimeLayer.Includes runtime)
    (valid : memory.validBlock block) (count : CountAt memory block Offset.zero rc)
    (cold : ¬ 1 < rc) (nonzero : rc ≠ 0)
    {later : Memory.State} (frontier : later.nextBlock = memory.nextBlock)
    (release : ∀ inner, memory.PreservesExistingBlocks inner →
      ∃ dropped, RefCountRuntimeLayer.ColdRelease inner block dropped ∧
        later.PreservesExistingBlocks dropped ∧ dropped.nextBlock = inner.nextBlock ∧
        ∀ other, ¬ memory.validBlock other → inner.AgreesAt dropped other) :
    PointerRun program runtime ids block memory later := by
  apply header.run scalar counts frontier
  intro inner preserved
  obtain ⟨dropped, step, frame⟩ := release inner preserved
  exact ⟨dropped, .cold (count.of_preservesExistingBlocks valid preserved) cold nonzero step, frame⟩

/-- The positive-count callback of the nonfinal source simulation. -/
theorem shared (header : ExternalHeader program ids)
    (scalar : IsScalarRuntimeLayer.Includes runtime)
    (counts : RefCountRuntimeLayer.Includes runtime)
    {storedMemory : Memory.State}
    (valid : memory.validBlock block) (count : CountAt memory block Offset.zero rc)
    (above : 1 < rc)
    (write : memory.store .int32 block 0 (.int (rc - 1).toUInt32) = some storedMemory) :
    PointerRun program runtime ids block memory storedMemory := by
  refine header.stored scalar counts valid count
    (CertiLean.Runtime.RcModel.decRef_of_one_lt above) ?_ write
  intro same
  have values := congrArg Int32.toInt same
  rw [CertiLean.Runtime.RcModel.toInt_sub_one above] at values
  omega

end ExternalHeader
end CertiLean.CompCert.V318.Concrete.Runtime.DecRef
