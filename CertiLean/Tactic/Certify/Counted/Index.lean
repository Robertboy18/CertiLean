/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Simulation.Concrete.Call.AllTables
import CertiLean.EmitC.NumberTrie

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.EmitC

/-- Index all function identifiers once for the absent tables of a program. -/
def functionNumbers (program : CheckedProgram) : KeyTrie Nat Unit :=
  KeyTrie.ofNumbers (program.input.definitions.filterMap fun entry =>
    match entry.2 with
    | .function _ => some entry.1.number
    | _ => none)

/-- Test table symbols against the shared index of functions. -/
def indexedAny (symbols : List String) (program : CheckedProgram) : Bool :=
  symbols.any fun symbol =>
    (functionNumbers program).hasNumber (LP64ClightContext.sourceIdentifier symbol).number

/-- Every matching function contributes its identifier to the index. -/
theorem definesAny_of_indexed {symbols : List String} {program : CheckedProgram}
    (checked : indexedAny symbols program = false) : definesAny symbols program = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨entry, member, hits⟩ := List.any_eq_true.mp found
  obtain ⟨kind, hit⟩ := Bool.and_eq_true_iff.mp hits
  obtain ⟨symbol, listed, same⟩ := List.any_eq_true.mp hit
  have seen : indexedAny symbols program = true := by
    refine List.any_eq_true.mpr ⟨symbol, listed, ?_⟩
    rw [functionNumbers, KeyTrie.hasNumber_ofNumbers, List.contains_iff_mem]
    refine List.mem_filterMap.mpr ⟨entry, member, ?_⟩
    rw [Clight.Positive.toNat_injective (beq_iff_eq.mp same)]
    cases h : entry.2 <;> simp_all
  exact Bool.false_ne_true (checked.symm.trans seen)

end CertiLean.CompCert.V318.Concrete.Runtime
