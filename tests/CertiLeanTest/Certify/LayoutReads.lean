/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Route.ShapedTest

/-! # Caller layouts and test observations -/

namespace CertiLeanTest.Certify.LayoutReads
open CertiLean.EndToEnd.ProjectTest

private def byteAtOne : Path := .stored true ⟨.anonymous, 1, 0, 0, 2⟩ 1 7

/-- The whole constructor at a nonzero offset gives the tested byte. -/
example :
    let (image, v) := sample byteAtOne
    Complete image.source.heap byteAtOne v.source := by
  refine .stored (fields := []) (words := []) (bytes := [0, 7]) ?_ rfl
  exact ⟨0, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A tag on an immediate is sufficient for a tag-only observation,
even when the selected source constructor also has a payload. -/
example (heap : CertiLean.Runtime.Heap) :
    reads heap (.last ⟨.anonymous, 1, 1, 0, 0⟩) (.tagged 1) = true := rfl

/-- The same observation does not prove that the caller supplied the payload. -/
example (heap : CertiLean.Runtime.Heap) :
    ¬ Complete heap (.last ⟨.anonymous, 1, 1, 0, 0⟩) (.tagged 1) := by
  intro h
  cases h with
  | immediate empty => contradiction
  | allocated obj =>
    obtain ⟨_, _, eq, _⟩ := obj
    contradiction

/-- A one-byte layout cannot witness the two-byte constructor. -/
example :
    let (image, v) := sample byteAtOne
    shaped image.source.heap v.source (.constructor [⟨1, 0, 0, 1⟩]) = false := rfl

end CertiLeanTest.Certify.LayoutReads
