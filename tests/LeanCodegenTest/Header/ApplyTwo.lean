/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegenTest.Header.OwnedApplication

/-!
# NON-VACUITY of the rules of `lean_apply_n` at a fixed arity above one

* `applyTwo_external`: on a fresh closure of `first(x, y) { return x; }` of arity 2 with no fixed
  argument, `lean_apply_2(t, a, b)` is an external call of
  `ClosureApplicationRuntimeLayer.extend ownedProgram (dispatcher ownedProgram)` at the fixed
  arity 2 (the rule `exclusive`, `ClosureApplicationRuntimeLayer.exclusive_external`): it calls
  `first` on `[a, b]`, frees the closure block and returns `a` with the empty trace.
* `exists_applyTwo_external`: the premises hold: some block holds `first`
  (`OwnedApplication.exists_firstBlock`) and `lean_alloc_closure` succeeds from every memory
  (`exists_closureAllocationMemory`).

One example: one closure, one callee, arity 2, the exclusive case.
-/

namespace LeanCodegenTest.Header.ApplyTwo

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EndToEnd
open LeanCodegenTest.Header.OwnedApplication

/-- The fixed arity 2, `lean_apply_2`. -/
abbrev arityTwo : ClosureApplicationHeaderClight.FixedArity := ⟨2, by decide, by decide⟩

/-- **The satisfiability instance of the rule `exclusive` at arity 2.** When `block` holds `first`
and `allocated` is the memory after `lean_alloc_closure(first, 2, 0)` from `memory`, the call
`lean_apply_2(t, a, b)` on the fresh closure `t` is an external call of `ownedRuntime` with the
empty trace that returns `a`, in the memory where the closure block is freed. -/
theorem applyTwo_external {block : Block}
    (found : (clightModel ownedProgram (dispatcher ownedProgram)).findFunction
      (.pointer block Offset.zero) = some (.internal firstFunction))
    {memory allocated : Memory.State}
    (allocation :
      closureAllocationMemory memory (.pointer block Offset.zero) 2 0 = some allocated)
    (fixed applied : UInt64) :
    ∃ finalMemory, ownedRuntime.externalCall
      (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arityTwo)
      [.pointer memory.nextBlock Offset.zero, .long fixed, .long applied] allocated
      (dispatcher ownedProgram).emptyTrace (.long fixed) finalMemory := by
  have valid : allocated.validBlock memory.nextBlock :=
    closureAllocationMemory_validBlock allocation
  obtain ⟨returnMemory, calleePreservation, calleeRun⟩ :=
    firstFunction_computes fixed applied allocated
  obtain ⟨calleeTraces, calleeSteps⟩ := calleeRun .stop
  have internal := Concrete.InternalSteps.ofSilent calleeSteps
  have agrees := calleePreservation.agrees memory.nextBlock valid
  exact ⟨_, ClosureApplicationRuntimeLayer.exclusive_external (fixedCount := 0) rfl
    ⟨by simp only [List.length_cons, List.length_nil]; decide, memory.nextBlock, [], rfl,
      closureAllocationMemory_referenceCountRead allocation,
      closureAllocationMemory_arityRead allocation,
      closureAllocationMemory_fixedCountRead allocation,
      closureAllocationMemory_functionRead allocation, rfl, rfl⟩
    found rfl internal.toSteps internal.traces_empty
    ⟨memory.nextBlock, rfl,
      Memory.State.mallocFree_eq_clearRange (size := closureAllocationBytes 0)
        (by rw [← agrees.load .int64 (-8)]; exact closureAllocationMemory_sizeWordRead allocation)
        (by decide) (by decide)
        (by
          rw [← agrees.rangePermission .current (-8) _ .freeable]
          exact closureAllocationMemory_freeable allocation)⟩⟩

/-- The premises of `applyTwo_external` hold: from every memory, for some block holding `first`,
`lean_alloc_closure(first, 2, 0)` gives a memory in which `lean_apply_2` on the fresh closure has
an answer of the rule `exclusive` at arity 2 returning its first applied argument. -/
theorem exists_applyTwo_external (memory : Memory.State) (fixed applied : UInt64) :
    ∃ (block : Block) (allocated finalMemory : Memory.State),
      closureAllocationMemory memory (.pointer block Offset.zero) 2 0 = some allocated ∧
      ownedRuntime.externalCall
        (ClosureApplicationRuntimeLayer.applyExternal LP64ClightContext.context arityTwo)
        [.pointer memory.nextBlock Offset.zero, .long fixed, .long applied] allocated
        (dispatcher ownedProgram).emptyTrace (.long fixed) finalMemory := by
  obtain ⟨block, found⟩ := exists_firstBlock
  obtain ⟨allocated, allocation⟩ :=
    exists_closureAllocationMemory memory (.pointer block Offset.zero) 2 0
  obtain ⟨finalMemory, call⟩ := applyTwo_external found allocation fixed applied
  exact ⟨block, allocated, finalMemory, allocation, call⟩

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms applyTwo_external exists_applyTwo_external

end LeanCodegenTest.Header.ApplyTwo
