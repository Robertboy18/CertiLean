/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLeanExamples.BubbleSort.Body
public import CertiLean.Source.Claim.Transfer
import all CertiLean
import all CertiLeanExamples.BubbleSort

/-!
# A source-to-C theorem for bubble sort

The compiler emits a recursive pass and a specialized fold. The pass reads
adjacent words and updates or copies a list cell. The fold does one pass
per input element. We check these local rules once and use the general
list theorems for all lengths, including zero.
-/

@[expose] public section

namespace CertiLean.Examples.BubbleSort

open Source.Claim Source.Claim.TaggedList EndToEnd

namespace Execution

/-- The comparison and the two ownership paths in the emitted pass implement
the same function. A shared list must stay intact for its other consumer. -/
theorem sweep : Sweep UInt32.toNat exchange bubblePass Pass where
  empty _ := rfl
  cons a b xs := by
    by_cases h : b < a <;> simp [bubblePass, outOfOrder, exchange, h]
  start := pass_nil
  reuse := pass_reuse
  copy := pass_copy

/-- The specialized fold borrows the original list until it has used
each of its cells to count a pass. -/
theorem loop : Repeat UInt32.toNat Pass Fold (bubbleSort.certified.input.listRun prims) where
  stop := fold_nil
  empty := fold_empty
  cons := fold_cons
  call := sort_entry

end Execution

/-- Check the full call graph and the representation of every input list. -/
theorem checked : Closing.Input.ListEntry bubbleSort.certified.input Execution.prims UInt32.toNat where
  graph := by constructor <;> kernel_rfl
  runs := bubbleSort.certified.refines_reached _ (.least _ _ _)
  arity := by kernel_rfl
  inj := fun _ _ h => UInt32.toNat_inj.mp h
  fit := Encoding.Buildable.tagged fun x => Nat.lt_trans x.toNat_lt (by decide)

/-- Identify the higher-order argument of the Lean fold with the pass
driver of the general loop theorem. -/
theorem bubbleSort_eq (xs : List UInt32) :
    bubbleSort xs = xs.foldl (round bubblePass) xs := by
  unfold bubbleSort
  congr 1
  funext ys _
  cases ys <;> rfl

/-- For every list of 32-bit words, the modeled C terminates and returns a
list representing the value of the original Lean function. -/
theorem bubbleSortC :
    TotalCorrect (clightMemorySystem bubbleSort.certified.input.program
      bubbleSort.certified.input.treeRuntime bubbleSort.certified.input.function)
      checked.inputs checked.outputs bubbleSort :=
  checked.total bubbleSort fun cells => by
    rw [bubbleSort_eq]
    exact Execution.loop.exec Execution.sweep cells

/-- Every execution of the modeled C sorts the given input list and preserves
the number of occurrences of every value. -/
theorem sortedPermutationC :
    Ensures (clightMemorySystem bubbleSort.certified.input.program
      bubbleSort.certified.input.treeRuntime bubbleSort.certified.input.function)
      checked.inputs checked.outputs (fun xs ys => ys.Pairwise (· ≤ ·) ∧ ys.Perm xs) :=
  bubbleSortC.ensures bubbleSort_correct

#assert_axioms Execution.sweep Execution.loop checked bubbleSortC sortedPermutationC

end CertiLean.Examples.BubbleSort
