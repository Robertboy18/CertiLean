/- Released under Apache 2.0 license as described in the file LICENSE. -/

import CertiLeanAsm.Family
import CertiLeanAsm.Entry
import CertiLeanExamples.BubbleSort
import CertiLean.Tactic.Axioms

/-!
# The x86-64 comparison for every pair of words

`computes_witness` uses the call with zeroes to obtain a register allocation
and a block order. `allPairs` checks those proposals with the two input words
left symbolic. `compares` concerns the compiled comparison for every pair.
-/

open CertiLean.EmitC

computes_witness CertiLean.Computes.outOfOrder
  (call := CertiLean.Examples.BubbleSort.outOfOrder 0 0)
  (entry := LP64ClightContext.sourceIdentifier "certilean_entry")
  (temp := LP64ClightContext.freshIdentifier 0)

namespace CertiLean.Computes.outOfOrder

open Oracles.Replay
open CompCert4Lean.Prototype (cfg)
open CompCert4Lean.Common.Behaviors CompCert4Lean.Common.Events CompCert4Lean.X86

/-- The actual entry calling the comparison on any two unsigned words. -/
noncomputable def comparison (p : UInt32 × UInt32) : Call :=
  call (every p.1 p.2)

/-- The same register assignment and block order work for every pair. -/
theorem allPairs : Valid comparison allocated ordered := by
  replay_compilation

/-- For all pairs the x86-64 comparison terminates silently, returning 1
exactly when the left element exceeds the right element. -/
theorem compares (a b : UInt32) :
    ∀ xi result, program_behaves (Asm.semantics cfg xi (allPairs.program (a, b))) result ↔
      result = Terminates E0
        (Translate.int32 (if a > b then 1 else 0)) := by
  have value : (if a > b then (1 : UInt32) else 0) =
      (Examples.BubbleSort.outOfOrder a b).toUInt8.toUInt32 := by
    by_cases h : a > b <;> simp [Examples.BubbleSort.outOfOrder, h] <;> rfl
  rw [value]
  exact allPairs.computes (a, b)

#assert_axioms translated compiled computes every
#assert_axioms op_refl pair_eq codes_eq check_eq validate_eq run_eq extract_eq compiles
#assert_axioms Valid.succeeds Valid.linked Valid.computes allPairs compares

end CertiLean.Computes.outOfOrder
