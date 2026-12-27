/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Exact.Array

/-! # Array store with a runtime bounds check

Lean 4.37.0, `lean.h` lines 1183–1190.

    static inline lean_object * lean_array_set(lean_obj_arg a, b_lean_obj_arg i, lean_obj_arg v) {
        if (lean_is_scalar(i)) {
            size_t idx = lean_unbox(i);
            if (idx < lean_array_size(a))
                return lean_array_uset(a, idx, v);
        }
        return lean_array_set_panic(a, v);
    }

The successful branch has the same arguments, result and effects as
`lean_array_fset`. The contract includes both branches of the subsequent
`lean_ensure_exclusive_array`. The bounds check holds on the *original*
array in either case. The panic branch is outside this contract.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract

open CertiLean.Source.Claim (ArrayFields arrayDataOffset)

/-- The checked entry reuses the counted store contract under its own C prototype. -/
def arraySetBangEntry : Entry :=
  { arraySetCountedEntry with spec := { arraySetCountedEntry.spec with name := "lean_array_set" } }

/-- Changing the C symbol leaves the exact counted store semantics intact. -/
instance arraySetBangEntry_exact : arraySetBangEntry.Exact :=
  ⟨(inferInstance : arraySetCountedEntry.Exact).only⟩

/-- Every call admitted by the counted contract has an odd index word whose
unboxed value is below the length read from the array passed to the call. -/
theorem arraySetBangEntry_below {ghost : MpzGhost} {args : List Value} {m out : Memory.State}
    {result : Value} (call : arraySetBangEntry.rule ghost args m result out) :
    ∃ block word x n c, args = [.pointer block Offset.zero, .long word, x] ∧
      ArrayFields m block n c ∧ word % 2 = 1 ∧ word.toNat / 2 < n := by
  have below {block n c i} (fields : ArrayFields m block n c) (lt : i < n) :
      (taggedWord i).toNat / 2 < n := by
    have fits : i < Source.Model.bound := by
      obtain ⟨-, -, -, le, cap⟩ := fields
      have bound : Source.Model.bound = 2 ^ 63 := rfl
      have words : UInt64.size = 2 ^ 64 := rfl
      unfold arrayDataOffset at cap
      omega
    rw [MpzGhost.taggedWord_toNat fits]
    omega
  rcases call with direct | copied
  · obtain ⟨_, _, _, _, _, _, _, rfl, fields, lt, -⟩ := direct
    exact ⟨_, _, _, _, _, rfl, fields, taggedWord_mod_two _, below fields lt⟩
  · obtain ⟨_, _, _, _, _, rfl, valid, fields, -, fits, -, copy, store⟩ := copied
    obtain ⟨_, _, _, _, _, _, _, same, after, lt, -⟩ := store
    cases same
    have size := (copy.fields valid fits fields.2.2.2.1).size_eq after
    exact ⟨_, _, _, _, _, rfl, fields, taggedWord_mod_two _, below fields (size.symm ▸ lt)⟩

/-- Every call of the original in-place, tagged-element contract is covered. -/
theorem arraySetBangEntry_of_inPlace {ghost : MpzGhost} {args : List Value} {m out : Memory.State}
    {result : Value} (call : arraySetEntry.rule ghost args m result out) :
    arraySetBangEntry.rule ghost args m result out :=
  Or.inl (ArraySetInPlace.releases call)

end CertiLean.CompCert.V318.Concrete.Runtime.Contract
