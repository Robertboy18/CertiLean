/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.CompCert.V318.Concrete.Laws

namespace CertiLean.CompCert.V318.Concrete.Memory

open ClightSemantics

/-- The current frame is live, and all blocks already valid before its entry are unchanged. -/
structure ActiveLocals (program : CheckedProgram) (runtime : Runtime.Interface)
    (locals : LocalEnvironment (clightModel program runtime)) (initial current : State) : Prop where
  allocated : LocalAllocationInvariant program.composites locals current
  preserved : initial.PreservesExistingBlocks current

namespace ActiveLocals

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {locals : LocalEnvironment (clightModel program runtime)}
  {temps : TempEnvironment (clightModel program runtime)}
  {function : Clight.Function} {arguments : List Value} {initial body current later : State}

/-- Fresh allocation and parameter binding establish the frame. -/
theorem ofEntry (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime)
    function arguments initial locals temps body) : ActiveLocals program runtime locals initial body :=
  ⟨functionEntry_localAllocationInvariant program runtime entry,
    functionEntry_preservesExistingBlocks program runtime entry⟩

/-- A subcall that preserves its caller's blocks keeps the caller frame live. -/
theorem afterCall (frame : ActiveLocals program runtime locals initial current)
    (call : current.PreservesExistingBlocks later) : ActiveLocals program runtime locals initial later :=
  ⟨frame.allocated.ofPreservesExistingBlocks call, frame.preserved.trans call⟩

/-- Store to a by-value local without changing the blocks that predate the frame. -/
theorem store (frame : ActiveLocals program runtime locals initial current)
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime)
      function arguments initial locals temps body)
    {identifier : Clight.Ident} {block : Block} {type : Clight.CType}
    (lookup : locals.lookup identifier = some (block, type)) (byValue : ByValueType type)
    (value : Value) : ∃ stored,
      (clightModel program runtime).assign type current block Offset.zero .full value stored ∧
      ActiveLocals program runtime locals initial stored := by
  obtain ⟨stored, assign⟩ := frame.allocated.toStoresAvailable.scalar (value := value) byValue lookup
  have fresh : ¬initial.validBlock block := fun valid =>
    (Laws.functionEntryPreexistingBlockDistinctFromLocals program runtime entry valid lookup) rfl
  exact ⟨stored, assign, frame.allocated.assign assign, frame.preserved.assignLocation fresh assign⟩

/-- Free this frame after intervening local writes and block-preserving subcalls. -/
theorem free (frame : ActiveLocals program runtime locals initial current)
    (entry : FunctionEntry1 (clightModel program runtime) (allocator program runtime)
      function arguments initial locals temps body) : ∃ final,
      (clightModel program runtime).freeLocals ((clightModel program runtime).blocksOfLocals locals)
        current final ∧ initial.PreservesExistingBlocks final := by
  obtain ⟨final, freed⟩ := frame.allocated.freeLocalsExists
    (functionEntry_localBlocksInjective program runtime entry)
  exact ⟨final, freed, frame.preserved.freeList (functionEntry_blocksOfLocalsFresh program runtime entry) freed⟩

end ActiveLocals

end CertiLean.CompCert.V318.Concrete.Memory
