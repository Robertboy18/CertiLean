/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.Let

/-!
# The fresh closure block of a partial-application let

`PapLetMemoryRun.freshClosure`: for a memory run of the emitted code of a partial-application
`let` (`PapLetMemoryRun`) whose local block is valid in the starting memory, with as many stored
targets as fixed arguments, each target related by `embedding` to the fixed argument at its index,
and only object values among the fixed arguments (`allObjectValues`), the fresh block
`memory.nextBlock` is in the final memory a closure block (`ClosureBlockRelation`) with the header
of `HeapObject.initialClosure function arity fixedArgs`. Nothing is assumed about the ownership of
other closures, so captured persistent static closures need no `malloc` size word or freeable
permission.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime
open Lean CertiLean.EmitC CertiLean.CompCert.V318

/-- The physical fresh closure is available without an ownership hypothesis for
older closures. In particular, captured persistent static closures need not carry
malloc metadata or freeable permission. -/
theorem PapLetMemoryRun.freshClosure
    {composites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {embedding : BlockEmbedding sourceNext targetNext}
    {code : Name → Value} {function : Name} {arity : Nat}
    {fixedArgs : List SourceValue} {targets : List Value}
    {memory finalMemory : Memory.State}
    (run : PapLetMemoryRun composites locals code function arity targets memory finalMemory)
    (localValid : memory.validBlock run.localBlock)
    (lengths : targets.length = fixedArgs.length)
    (related : ∀ (index : Nat) sourceValue targetValue,
      fixedArgs[index]? = some sourceValue → targets[index]? = some targetValue →
        EmbeddedValueRelation embedding sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ClosureBlockRelation embedding code
      (CertiLean.Runtime.HeapObject.initialClosure function arity fixedArgs).header
      function arity fixedArgs finalMemory memory.nextBlock := by
  have allocated := run.allocated
  rw [lengths] at allocated
  obtain ⟨initializedMemory, initialized⟩ :=
    exists_closureSetMemory memory.nextBlock 0 targets run.allocatedMemory (by
      intro position fits
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (by omega))
  have freshRelation :=
    closureBlockRelation_of_initialization run.codePointer allocated initialized lengths related
      objects
  have agreeOutside :
      ∀ block, block ≠ run.localBlock → initializedMemory.AgreesAt finalMemory block := by
    intro block different
    have assignedAgreement : run.allocatedMemory.AgreesAt run.assignedMemory block :=
      Memory.assignLocation_agreesAt_of_ne different run.assigned
    by_cases freshEq : block = memory.nextBlock
    · subst freshEq
      exact closureSetMemory_agreesAt assignedAgreement initialized run.set
    · exact
        ((Closure.closureSetMemory_agreesAt_of_ne freshEq initialized).symm.trans
          assignedAgreement).trans
          (Closure.closureSetMemory_agreesAt_of_ne freshEq run.set)
  have finalFrontier : finalMemory.nextBlock = initializedMemory.nextBlock := by
    rw [closureSetMemory_nextBlock run.set, Memory.nextBlock_assignLocation run.assigned,
      closureSetMemory_nextBlock initialized]
  exact freshRelation.ofAgreesAt finalFrontier
    (agreeOutside memory.nextBlock
      (fun equal => memory.validBlock_ne_nextBlock run.localBlock localValid equal.symm))

end CertiLean.CompCert.V318.Concrete.Runtime
