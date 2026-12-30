/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Runtime.Header.Inline.Loop
public import CertiLean.Runtime.Header.Inline.Read

/-!
# Read-only Clight loops over input memory

`computes_of_runs` starts from arbitrary memory. A loop over an input
buffer instead starts from any memory preserving the caller's blocks.
The block preservation theorem for `Runs` is unchanged.
-/

@[expose] public section

namespace CertiLean.Runtime.Header.Inline

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Laws

/-- A function that runs its body to a return in every memory preserving
the input blocks is a read from those blocks. -/
theorem reads_of_runs {p : CheckedProgram} {rt : Concrete.Runtime.Interface}
    {function : Clight.Function} {arguments : List Concrete.Value} {result : Concrete.Value} {input : Memory.State}
    (names : ((function.parameters ++ function.variables).map Prod.fst).Nodup)
    (byValue : ∀ parameter ∈ function.parameters, ByValueType parameter.2)
    (length : function.parameters.length = arguments.length)
    (body : ∀ initial locals temps m,
      FunctionEntry1 (clightModel p rt) (allocator p rt) function arguments initial locals temps m →
      input.PreservesExistingBlocks m →
      ∃ after, Runs (clightModel p rt) locals function.returnType function.body temps m
        (.returned result after)) :
    Reads p rt input function arguments result where
  frontier := rfl
  run later kept := by
    obtain ⟨locals, temps, m, entry⟩ :=
      functionEntry_nonempty p rt function arguments later names byValue length
    have entered := Memory.functionEntry_preservesExistingBlocks p rt entry
    obtain ⟨after, run⟩ := body later locals temps m entry (kept.trans entered)
    obtain ⟨frame, invariant⟩ := run.frame (functionEntry_localFresh entry) entered
      (Memory.functionEntry_localAllocationInvariant p rt entry)
    obtain ⟨final, freed⟩ :=
      invariant.freeLocalsExists (Memory.functionEntry_localBlocksInjective p rt entry)
    have preserved := frame.freeList (Memory.functionEntry_blocksOfLocalsFresh p rt entry) freed
    refine ⟨final, kept.trans preserved, preserved.outside _, CallReturnsFrom.callReturns ?_⟩
    intro continuation
    obtain ⟨traces, steps⟩ :=
      run.sound (entry := Clight1FunctionEntry p rt) continuation final freed
    exact ⟨_, Steps.internal_function _ _ _ _ _ _ _ _ _ entry steps⟩

end CertiLean.Runtime.Header.Inline
