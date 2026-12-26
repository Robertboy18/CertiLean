/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLeanExamples.PairWith.ClosureRun
import CertiLean.Simulation.Concrete.Heap.Header.Heap

/-!
# The header tags after the closure of `pairWith`

`closure_stateRelation` relates the source state holding the closure `pap pair x` to the final
memory of the closure's construction by the generated-function state relation and the closure
heap relation. In the same world and memory every heap object also has its tag in the header of
its block (`EmbeddedHeaderHeapRelation`), the fact that a case split with a `default` arm reads:

* `closure_headerHeapRelation`: for every memory, every code map that sends `pair` to a pointer
  and every tagged natural `x` below the small-natural bound, a final memory of the closure's
  construction in which the source state holding the closure has the generated-function state
  relation and the header tag relation, by `EmbeddedHeaderHeapRelation.ofConstructorsClosures`
  (the heap holds the closure alone, tag 245).
-/

namespace CertiLean.EndToEnd.PairWith

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC

/-- The closure `pap pair x` of `pairWith`, built from the empty source state in the entry world
of every memory as in `closure_stateRelation`: the source state holding it has the
generated-function state relation and the header tag relation to the final memory. -/
theorem closure_headerHeapRelation
    {code : Name → Value} {functionBlock : Block} {functionOffset : Offset}
    (codePointer : code ``pair = .pointer functionBlock functionOffset)
    (ids : ProjectionHeaderClight.Identifiers) (composites : CompositeEnvironment)
    (memory : Memory.State) {digits : DigitTable} {payload : Nat}
    (fits : payload < CertiLean.Runtime.smallNatBound CertiLean.RuntimeLimits.lean64) :
    ∃ finalMemory,
      GeneratedFunctionStateRelation ids composites
          (ClightSemantics.emptyLocalEnvironment (clightModel checked (dispatcher checked)))
          (BlockAllocation.entry memory.nextBlock digits).extend
          (CertiLean.Runtime.State.empty.allocateClosure ``pair 2 [.tagged payload]).1
          finalMemory ∧
        EmbeddedHeaderHeapRelation (BlockAllocation.entry memory.nextBlock digits).extend.embedding
          (CertiLean.Runtime.State.empty.allocateClosure ``pair 2 [.tagged payload]).1.heap
          finalMemory := by
  obtain ⟨_, finalMemory, _, _, state, closures, _, _⟩ :=
    closure_stateRelation codePointer ids composites memory (digits := digits) fits
  exact ⟨finalMemory, state, .ofConstructorsClosures state.runtime.constructors closures
    ConstructorClosureHeap.empty.allocateClosure⟩

end CertiLean.EndToEnd.PairWith
