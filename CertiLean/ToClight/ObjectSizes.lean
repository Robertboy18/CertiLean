/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Lowering.LP64

/-!
# The LP64 sizes of the static object types, by table

`objectSizeOf` is `sizeof` on the LP64 target for the types of the constant expressions of
static objects, with the sizes of the object structures of `Objects.typeNames` written out:
`size_t` and pointers have 8 bytes, and the ten object structures the sizes that
`LP64ClightContext.objectCompositeSizes` gives them. `surfaceSizeOf_sourceIdentifier` proves,
for every type, that it is `surfaceSizeOf LP64ClightContext.sourceIdentifier`, which computes
the size of an object structure with CompCert's layout functions over all ten object
composites (`Objects.compositeSize?`). A kernel check that decodes static objects with
`objectSizeOf` compares the type name with the table and computes no layout.
-/

@[expose] public section

namespace CertiLean.EmitC.ToClight

section ByteComparisons

attribute [local instance high] Utf8.decEq

/--
`sizeof` on the LP64 target for the types of the constant expressions of static objects:
`size_t` and pointers have 8 bytes, and the object structures of `Objects.typeNames` have the
sizes of `lean.h` on x86-64 that `LP64ClightContext.objectCompositeSizes` states. Type names are
compared by their UTF-8 bytes (`Utf8.decEq`), as in `surfaceSizeOf`.
-/
def objectSizeOf : Surface.CType → Option Nat
  | .size => some 8
  | .pointer _ => some 8
  | .named name =>
      if name = "lean_object" then some 8
      else if name = "lean_ctor_object" then some 8
      else if name = "lean_array_object" then some 24
      else if name = "lean_sarray_object" then some 24
      else if name = "lean_string_object" then some 32
      else if name = "lean_closure_object" then some 24
      else if name = "lean_ref_object" then some 16
      else if name = "lean_thunk_object" then some 24
      else if name = "lean_task_imp" then some 32
      else if name = "lean_task_object" then some 24
      else none
  | _ => none

end ByteComparisons

/-- `objectSizeOf` is `surfaceSizeOf` with the LP64 identifiers, for every type: on an object
structure of `Objects.typeNames` both are its CompCert size, on every other type name both are
`none`. -/
theorem surfaceSizeOf_sourceIdentifier :
    surfaceSizeOf LP64ClightContext.sourceIdentifier = objectSizeOf := by
  funext type
  cases type with
  | named name =>
      by_cases member : name ∈ Objects.typeNames
      · simp only [Objects.typeNames, List.mem_cons, List.mem_nil_iff, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide +kernel
      · have absent : @List.contains String (@instBEqOfDecidableEq String Utf8.decEq)
            Objects.typeNames name = false := by
          rw [Utf8.beq_eq, Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
          exact member
        simp only [Objects.typeNames, List.mem_cons, List.mem_nil_iff, or_false, not_or] at member
        obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10⟩ := member
        simp only [surfaceSizeOf, absent, objectSizeOf, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10,
          Bool.false_eq_true, ↓reduceIte]
  | _ => rfl

end CertiLean.EmitC.ToClight
