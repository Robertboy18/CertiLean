/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Source.Ownership.Holds

/-! # Constructor forests built from fresh roots -/

@[expose] public section

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime

/-- A stack of disjoint arguments. A constructor consumes its fields and
pushes one fresh root. Tagged scalars need no heap cell. -/
inductive FreshImage : HeapImage → List ImageValue → Prop where
  | empty : FreshImage [] []
  | tagged {image roots n} (prior : FreshImage image roots)
      (small : n < smallNatBound RuntimeLimits.lean64) : FreshImage image (.tagged n :: roots)
  | ctor {image rest} (obj : ConstructorImage)
      (prior : FreshImage image (obj.objectFields ++ rest))
      (tag : obj.tag ≤ RuntimeLimits.lean64.maxCtorTag)
      (fields : obj.objectFields.length < RuntimeLimits.lean64.maxCtorFields)
      (bytes : RuntimeLimits.lean64.wordBytes * obj.usizeFields.length +
        obj.scalarBytes.length < RuntimeLimits.lean64.maxCtorScalarBytes) :
      FreshImage (image ++ [obj]) (.ref image.length :: rest)

namespace FreshImage

/-- Appending a constructor checks it against the old frontier. -/
private theorem snoc {image : HeapImage} {start : Nat} {obj : ConstructorImage}
    (prior : HeapImage.WellFormedFrom start image)
    (valid : obj.WellFormed (start + image.length)) :
    HeapImage.WellFormedFrom start (image ++ [obj]) := by
  induction image generalizing start with
  | nil => exact ⟨valid, trivial⟩
  | cons head tail ih =>
    refine ⟨prior.1, ih prior.2 ?_⟩
    rw [show start + 1 + tail.length = start + (head :: tail).length by simp; omega]
    exact valid

/-- Each field refers to an earlier object, and every live root is in range. -/
theorem wellFormed {image roots} (fresh : FreshImage image roots) :
    image.WellFormed ∧ ∀ root ∈ roots, root.WellFormed image.length := by
  induction fresh with
  | empty => exact ⟨trivial, by simp⟩
  | tagged prior small ih =>
    refine ⟨ih.1, fun root mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · exact small
    · exact ih.2 root mem
  | @ctor image rest obj prior tag fields bytes ih =>
    refine ⟨snoc ih.1 ?_, fun root mem => ?_⟩
    · rw [Nat.zero_add]
      exact ⟨tag, fields, fun v h => ih.2 v (List.mem_append_left _ h), bytes⟩
    · rcases List.mem_cons.mp mem with rfl | mem
      · simp [ImageValue.WellFormed]
      · have ok := ih.2 root (List.mem_append_right _ mem)
        cases root with
        | tagged => exact ok
        | ref => simp [ImageValue.WellFormed] at ok ⊢; omega

/-- Every allocated object occurs exactly once, either in a field or among the roots. -/
theorem count {image roots} (fresh : FreshImage image roots) (i : Nat) :
    ownedAddressCount i ((image.flatMap (·.objectFields) ++ roots).map ImageValue.source) =
      if i < image.length then 1 else 0 := by
  induction fresh with
  | empty => simp
  | tagged prior small ih =>
    simpa [ImageValue.source, ownedAddressCount_append] using ih
  | @ctor image rest obj prior tag fields bytes ih =>
    simp [List.flatMap_append, ownedAddressCount_append, ImageValue.source,
      Value.ownedAddressCount] at ih ⊢
    by_cases lo : i < image.length
    · rw [ite_eq_left lo] at ih
      rw [ite_eq_left (Nat.lt_succ_of_lt lo), ite_eq_right (Nat.ne_of_gt lo)]
      omega
    · rw [ite_eq_right lo] at ih
      by_cases eq : image.length = i
      · rw [ite_eq_left (show i < image.length + 1 by omega), ite_eq_left eq]
        omega
      · rw [ite_eq_right (show ¬i < image.length + 1 by omega), ite_eq_right eq]
        omega

/-- Removing the roots leaves at most one occurrence of each address among the fields. -/
theorem unshared {image roots} (fresh : FreshImage image roots) :
    Source.Ownership.Invariant.ImageUnshared image [] := by
  intro index lt
  have h := fresh.count index
  simp [ownedAddressCount_append, lt] at h ⊢
  omega

end FreshImage
end CertiLean.EndToEnd
