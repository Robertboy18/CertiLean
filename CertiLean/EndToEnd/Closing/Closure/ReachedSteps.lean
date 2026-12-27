/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Closure.Reached

/-!
# The steps of the reached closure memories

`ClosureEntryReached` has one step for each emitted closure placement (`place`) and one for each
emitted constructor allocation (`construct`), and each step can be taken from every reached
world, source state and memory: `lean_alloc_ctor` and the stores of its object fields succeed
from every memory (`ClosureEntryReached.exists_construct`), and so do `lean_alloc_closure` and
the stores of its fixed arguments (`ClosureEntryReached.exists_place`). So placements and
constructor objects can be mixed in any order, and the closure claims at reached memories
(`ClosureReachedRun`) give their runs from every such memory.

Calls are not steps of `ClosureEntryReached`: a call changes the counts of the source heap, and
every object of a reached source state has the count 1
(`ClosureEntryReached.heap_singleThreaded_one`). After a call, `ClosureReachedRun` gives the
caller conditions `ClosureCallerReady` at the final memory (readiness, not reachability), from
which the next certified call runs by `ClosureCallerReady.call`.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- **A constructor object can be allocated at every reached memory.** From every reached world,
source state and memory, the memory of the emitted `lean_alloc_ctor` of a constructor within the
runtime limits and of the stores of object fields related to their targets is reached, with the
source state of `state.allocateConstructor info fields` (`ClosureEntryReached.construct`), since
`lean_alloc_ctor` succeeds from every memory (`ConstructorAllocationMemory.exists_transition`).
For every program and code map. -/
theorem ClosureEntryReached.exists_construct {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {info : Lean.Compiler.LCNF.CtorInfo} {fields : List SourceValue} {targets : List Value}
    (reached : ClosureEntryReached program code allocation state memory)
    (readiness : CtorReady RuntimeLimits.lean64 info) (arity : fields.length = info.size)
    (lengths : targets.length = fields.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fields[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fields) :
    ∃ finalMemory, ClosureEntryReached program code allocation.extend
      (state.allocateConstructor info fields).1 finalMemory := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    ConstructorAllocationMemory.exists_transition memory info.cidx info.size info.usize info.ssize
  exact ⟨_, .construct reached readiness arity lengths related objects allocated⟩

/-- **A closure can be placed at every reached memory.** From every reached world, source state
and memory, the memory of the emitted `lean_alloc_closure(code function, arity, n)` and of the
`n` stores of fixed-argument targets related to the fixed arguments is reached, with the source
state of `state.allocateClosure function arity fixedArgs` (`ClosureEntryReached.place`), for a
function that `code` points to and an arity below `2 ^ 16` above `n`: `lean_alloc_closure`
succeeds from every memory (`exists_closureAllocationMemory`) and leaves its fixed-argument slots
writable (`closureAllocationMemory_argumentWritable`, `exists_closureSetMemory`). For every
program and code map. -/
theorem ClosureEntryReached.exists_place {program : CheckedProgram} {code : Name → Value}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}
    {function : Name} {arity : Nat} {fixedArgs : List SourceValue} {targets : List Value}
    {functionBlock : Block} {functionOffset : Offset}
    (reached : ClosureEntryReached program code allocation state memory)
    (arityFit : arity < 2 ^ 16) (numFixedFit : fixedArgs.length < arity)
    (codePointer : code function = .pointer functionBlock functionOffset)
    (lengths : targets.length = fixedArgs.length)
    (related :
      ∀ (index : Nat) sourceValue targetValue, fixedArgs[index]? = some sourceValue →
        targets[index]? = some targetValue → allocation.ValueRelation sourceValue targetValue)
    (objects : CertiLean.Runtime.allObjectValues fixedArgs) :
    ∃ finalMemory, ClosureEntryReached program code allocation.extend
      (state.allocateClosure function arity fixedArgs).1 finalMemory := by
  obtain ⟨allocatedMemory, allocated⟩ :=
    exists_closureAllocationMemory memory (code function) arity fixedArgs.length
  obtain ⟨finalMemory, set⟩ := exists_closureSetMemory memory.nextBlock 0 targets allocatedMemory
    fun position inside => by
      rw [Nat.zero_add]
      exact closureAllocationMemory_argumentWritable allocated (by omega)
  exact ⟨finalMemory,
    .place reached arityFit numFixedFit codePointer lengths related objects allocated set⟩

end CertiLean.EndToEnd
