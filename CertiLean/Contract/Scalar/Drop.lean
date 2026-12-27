/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Scalar.Empty
public import CertiLean.Simulation.Concrete.Main.DecRef

/-!
# Releasing the source of a scalar-array copy

Once the header supplies the allocation size, neither the width nor the
number of elements affects reference counting. No element contains a child
to release. A surviving block is unchanged apart from its count word.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.Runtime.RcModel (decRef)

/-- The drop changes at most one block. If that block survives, the only
possible store is a write of the new reference count at offset zero. -/
structure Dropped (m out : Memory.State) (b : Block) (r : Int32) : Prop where
  release : DecRefRuntimeLayer.Release m b out
  frontier : out.nextBlock = m.nextBlock
  agrees : ∀ a, a ≠ b → m.AgreesAt out a
  survives : ∀ r', decRef r = some r' →
    (r' = r ∧ out = m) ∨ (r ≠ 0 ∧ m.store .int32 b 0 (.int r'.toUInt32) = some out)

/-- All count transitions, including a persistent object, an unchanged
count and the final release of a scalar allocation, have a concrete run.
The header and the write permission are required only for counted arrays. -/
theorem drop {m : Memory.State} {b : Block} {r : Int32}
    (count : DecRef.CountAt m b Offset.zero r)
    (header : r ≠ 0 → SpecialHeader .scalarArray m b)
    (writable : r ≠ 0 → m.validAccess .int32 b 0 .writable = true) :
    ∃ out, Dropped m out b r := by
  cases h : decRef r with
  | none =>
    have nz : r ≠ 0 := by rintro rfl; cases h
    have low : ¬ 1 < r := by
      intro high
      rw [CertiLean.Runtime.RcModel.decRef_of_one_lt high] at h
      cases h
    have cold : CertiLean.Runtime.RcModel.decRefCold r = none := by
      simpa [decRef, low, nz] using h
    obtain ⟨out, _, freed, -⟩ := (header nz).mallocFree
    exact ⟨out, .cold count low nz (.released count cold
      (.scalar (.intro (.inr (.inl rfl)) (header nz).tagRead (header nz).sized freed) .done)),
      Memory.State.nextBlock_mallocFree freed,
      fun _ ne => Memory.State.mallocFree_agreesAt_of_ne ne freed, by simp [h]⟩
  | some next =>
    by_cases same : next = r
    · subst next
      refine ⟨m, .of_decRef count h (.inl ⟨rfl, rfl⟩), rfl, fun _ _ => .refl _ _, ?_⟩
      intro r' eq
      exact .inl ⟨Option.some.inj (eq.symm.trans h), rfl⟩
    have nz : r ≠ 0 := by
      rintro rfl
      exact same (Option.some.inj h).symm
    obtain ⟨out, stored⟩ := m.store_exists_of_validAccess .int32 b 0 (.int next.toUInt32)
      (writable nz)
    refine ⟨out, .of_decRef count h (.inr ⟨same, stored⟩),
      Memory.State.nextBlock_store stored, fun _ ne => Memory.State.store_agreesAt_of_ne ne stored, ?_⟩
    intro r' eq
    cases h.symm.trans eq
    exact .inr ⟨nz, stored⟩

end CertiLean.CompCert.V318.Concrete.Runtime.Contract.ScalarArray
