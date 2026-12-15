/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.KindedEntry
import CertiLean.Tactic.Axioms

/-!
# Instances of the entry facts of a kinded closure call

The bound of `Value.ObjectCaseTagBounded` is needed and a `live` shape does not give it; a shape
context that claims a constructor shape for a kinded parameter gives it; and the heap of a heap
image has `OtherHeaders`, the first further entry premise of the shaped closure call. Each
example is one instance; the theorems they use hold for every program.
-/

namespace CertiLeanTest.Closure.KindedEntry

open Lean Lean.Compiler.LCNF
open CertiLean
open CertiLean.Simulation.Concrete.Heap
open CertiLean.CompCert.V318.Concrete.Runtime

/-- `lean_box(2^32)` is not bounded: its `unsigned` tag read would be `0`. -/
theorem not_bounded : ¬ (CertiLean.Runtime.Value.tagged UInt32.size).ObjectCaseTagBounded :=
  fun bounded => by cases bounded with | tagged _ fits => exact Nat.lt_irrefl _ fits

/-- The `unsigned` truncation of `2^32` is `0`. -/
example : (UInt32.ofNat UInt32.size).toNat = 0 := by decide

/-- A `live` value need not be bounded, so `ObjectShape.caseBounded` excludes `live`. -/
example (heap : CertiLean.Runtime.Heap) :
    ObjectShape.Holds heap .live (.tagged UInt32.size) ∧
      ¬ (CertiLean.Runtime.Value.tagged UInt32.size).ObjectCaseTagBounded :=
  ⟨.liveTagged _ uint32Size_lt_smallNatBound, not_bounded⟩

/-- An object parameter `x`. -/
def xParam : Param .impure where
  fvarId := ⟨`x⟩
  binderName := `x
  type := ImpureType.object
  borrow := false

/-- Typing does not give the bound: `lean_box(2^32)` is a typed argument of the object parameter
`x`, kinded, and not bounded. -/
example :
    ParametersTyped [xParam] [CertiLean.Runtime.Value.tagged UInt32.size] ∧
      ¬ ∀ value ∈ keptArguments (fun _ => true) [xParam]
          [CertiLean.Runtime.Value.tagged UInt32.size], value.ObjectCaseTagBounded :=
  ⟨.cons (.tagged _ _ rfl) .nil, fun bounded => not_bounded (bounded _ (by simp [keptArguments]))⟩

/-- A context that claims a constructor shape of no layouts for every local. -/
def constructorContext : ShapeContext := fun _ => some (.constructor [])

/-- The check `kindsShaped` passes for a kinded `x` under a constructor shape claim. -/
example : kindsShaped constructorContext (fun _ => true) [xParam] = true := by decide

/-- The check fails under a `live` claim. -/
example : kindsShaped (fun _ => some .live) (fun _ => true) [xParam] = false := by decide

/-- The kinded argument `lean_box(3)` of `x`, shaped and typed, is bounded. -/
example (heap : CertiLean.Runtime.Heap) :
    ∀ value ∈ keptArguments (fun _ => true) [xParam] [CertiLean.Runtime.Value.tagged 3],
      value.ObjectCaseTagBounded :=
  ParametersShaped.caseTagBounded (context := constructorContext) (heap := heap)
    ⟨fun _ found => by cases found; exact .constructorTagged _ _ (by decide), trivial⟩
    (.cons (.tagged _ _ rfl) .nil) (by decide)

/-- The source heap of every heap image has `OtherHeaders`, here at the image of no objects. -/
example {sourceNext : SourceAddress} {targetNext : CertiLean.CompCert.V318.Concrete.Block}
    (embedding : BlockEmbedding sourceNext targetNext)
    (memory : CertiLean.CompCert.V318.Concrete.Memory.State) :
    OtherHeaders embedding (HeapImage.source []).heap memory :=
  HeapImage.otherHeaders [] embedding memory

/-- Every world over the source state of every heap image meets the first further entry premise
`otherHeadersAt` of `ClosureCasesReadyOn.closureCountedCallRunToShaped`. -/
example (image : HeapImage) (allocation : BlockAllocation)
    (memory : CertiLean.CompCert.V318.Concrete.Memory.State) :
    otherHeadersAt allocation image.source memory :=
  image.otherHeaders allocation.embedding memory

/--
info: #assert_axioms: checked 6, all within [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#assert_axioms ObjectTagDiscriminant.caseTagBounded ObjectShape.Holds.caseTagBounded
  ParametersShaped.caseTagBounded OtherHeaders.of_constructors HeapImage.otherHeaders
  ClosureCasesReadyOn.closureCountedCallRunToShaped

end CertiLeanTest.Closure.KindedEntry
