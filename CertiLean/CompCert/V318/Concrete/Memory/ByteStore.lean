/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.CompCert.V318.Concrete.Memory.StoreStore
public import CertiLean.CompCert.V318.Concrete.Memory.StoreLoad

/-!
# Reading a byte-range write as individual C stores

A write of an arbitrary list of bytes can be executed by unsigned character
assignments in order. Every intermediate memory keeps the permissions of
the initial block. No equivalence of pointers or disjointness is assumed.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Memory.State

variable {m out : State} {b : Block} {i : Int}

/-- Writing an empty range leaves even the target block unchanged. -/
theorem eq_of_storeBytes_nil (done : m.storeBytes b i [] = some out) : out = m := by
  rw [eq_of_storeBytes done, setCells, updateBlock_self]

/-- Split a range write into its first unsigned byte and a range at the next address. -/
theorem storeBytes_cons {x : UInt8} {xs : List MemValue}
    (done : m.storeBytes b i (.byte x :: xs) = some out) :
    ∃ next, m.store .int8Unsigned b i (.int x.toUInt32) = some next ∧
      next.storeBytes b (i + 1) xs = some out := by
  have range : m.rangePermission .current b i (i + (xs.length + 1 : Nat)) .writable = true := by
    unfold storeBytes at done
    split at done
    · assumption
    · contradiction
  have valid : m.validAccess .int8Unsigned b i .writable = true := by
    rw [validAccess, Bool.and_eq_true]
    refine ⟨rangePermission_of_subrange _ _ _ _ _ _ _ _ range ?_ ?_ ?_ ?_, ?_⟩
    all_goals simp [Int.ofNat_eq_natCast, chunkSize, aligned, chunkAlignment] <;> omega
  obtain ⟨next, first⟩ := m.store_exists_of_validAccess _ _ _ (.int x.toUInt32) valid
  refine ⟨_, first, ?_⟩
  have tail : next.rangePermission .current b (i + 1) (i + 1 + Int.ofNat xs.length) .writable = true := by
    rw [rangePermission_store first]
    simp only [Int.ofNat_eq_natCast]
    apply rangePermission_of_subrange _ _ _ _ _ _ _ _ range <;> omega
  rw [eq_of_storeBytes done, storeBytes, ite_eq_left tail, eq_of_store first]
  simp only [encode, bytesOfNat_uint8, injectBytes, List.map_cons, List.map_nil,
    setCells, updateBlock_same, updateBlock_updateBlock]

end CertiLean.CompCert.V318.Concrete.Memory.State
