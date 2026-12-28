/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Route.CellWord
public import CertiLean.Simulation.Concrete.Call.Header
public import CertiLean.Simulation.Concrete.Call.Types
import all CertiLean.EndToEnd.Closing.Route.CellWord

/-! # LP64 size-word operations on the emitted header functions

The input and result of the optimized program are target words. The
conversion to Lean's `USize` is a separate claim about the host.
-/

public section

namespace CertiLean.EndToEnd.CellReplay.SizeWord

open Lean CertiLean.EmitC CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline CertiLean.Tactic.Header

/-- The lookup is part of the result, so a missing header row cannot satisfy it. -/
def Runs (f : Name) (vs : List SourceValue) (v : SourceValue) : Prop :=
  ∃ row, Header.rowBodyOf? f = some row ∧
    (∀ ty, Direct.ofImpureType ty = .ok (CallResultType.rowType row.row.result) →
      GeneratedValueType v ty) ∧
    ∀ (p : CheckedProgram) (rt : Runtime.Interface) (ids : String → Clight.Ident),
      Function.Injective ids →
      ∀ (a : BlockAllocation) (args : List Value), a.ArgumentsRelation vs args →
        ∃ out, Computes p rt (row.function ids) args out ∧
          ∀ b : BlockAllocation, b.ValueRelation v out

/-- All binary rows decode the same two 64-bit words. The operation determines
whether the result is a size word or a Boolean. -/
private theorem pair {f : Name} (x y : UInt64) (k : Source.ScalarKind) (z : k.Word)
    {row : Header.RowBody} (found : Header.rowBodyOf? f = some row)
    (kind : row.row.result = .word k)
    (step : ∀ (p : CheckedProgram) (rt : Runtime.Interface) (ids : String → Clight.Ident),
      Function.Injective ids → Computes p rt (row.function ids) [.long x, .long y]
        (Header.scalarValue k z)) :
    Runs f [.scalar (.usize x), .scalar (.usize y)] (.scalar (k.scalar z)) := by
  refine ⟨row, found, ?_, fun p rt ids inj a args related => ?_⟩
  · intro ty emitted
    rw [kind] at emitted
    apply (GeneratedValueType.scalar (k.scalar z)).ofSameEmission
    exact emitted.trans (by cases k <;> rfl)
  obtain rfl := Header.argumentValues_of_words? (kinds := [.word .usize, .word .usize])
    (words := (x, y, ())) rfl related
  exact ⟨_, step p rt ids inj, fun b => Header.scalarValue_related b k z⟩

/-- Casting to the LP64 index type preserves every bit. -/
private theorem index (x : UInt64) :
    Runs ``UInt64.toUSize [.scalar (.uint64 x)] (.scalar (.usize x)) := by
  refine ⟨_, rfl, ?_, fun p rt ids _ a args related => ?_⟩
  · exact fun _ h => (GeneratedValueType.scalar (.usize x)).ofSameEmission h
  obtain rfl := Header.argumentValues_of_words? (kinds := [.word .uint64])
    (words := (x, ())) rfl related
  exact ⟨_, UIntType.computes_conversion .uint64 .uint64 trivial x,
    fun b => Header.scalarValue_related b .usize x⟩

/-- Target arithmetic uses the `UInt64` laws for the very same Clight
expressions. The size-specific multiplication and shifts have their own bodies. -/
private theorem arithmetic {op : Binary} (mem : op ∈ operations) (x y : UInt64) :
    Runs op.name [.scalar (.usize x), .scalar (.usize y)] (.scalar (.usize (op.apply x y))) := by
  simp only [operations, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine pair x y .usize (UInt64.add x y) rfl rfl fun p rt ids inj => ?_
    exact UInt64.computes_add (inj.ne (by decide +kernel)) x y
  · refine pair x y .usize (UInt64.sub x y) rfl rfl fun p rt ids inj => ?_
    exact UInt64.computes_sub (inj.ne (by decide +kernel)) x y
  · refine pair x y .usize (UInt64.mul x y) rfl rfl fun p rt ids inj => ?_
    exact UIntType.computes_sizeMul_words (inj.ne (by decide +kernel)) x y
  · refine pair x y .usize (UInt64.div x y) rfl rfl fun p rt ids inj => ?_
    exact UInt64.computes_div (inj.ne (by decide +kernel)) (ids UIntHeaderClight.temporaryName) x y
  · refine pair x y .usize (UInt64.mod x y) rfl rfl fun p rt ids inj => ?_
    exact UInt64.computes_mod (inj.ne (by decide +kernel)) (ids UIntHeaderClight.temporaryName) x y
  · refine pair x y .usize (UInt64.land x y) rfl rfl fun p rt ids inj => ?_
    exact UInt64.computes_land (inj.ne (by decide +kernel)) x y
  · refine pair x y .usize (UInt64.lor x y) rfl rfl fun p rt ids inj => ?_
    exact UInt64.computes_lor (inj.ne (by decide +kernel)) x y
  · refine pair x y .usize (UInt64.xor x y) rfl rfl fun p rt ids inj => ?_
    exact UInt64.computes_xor (inj.ne (by decide +kernel)) x y
  · refine pair x y .usize (UInt64.shiftLeft x y) rfl rfl fun p rt ids inj => ?_
    exact UIntType.computes_sizeShift_words (inj.ne (by decide +kernel)) .shiftLeft x y _
      (UIntType.binary_shiftLeft_uint64Type x y)
  · refine pair x y .usize (UInt64.shiftRight x y) rfl rfl fun p rt ids inj => ?_
    exact UIntType.computes_sizeShift_words (inj.ne (by decide +kernel)) .shiftRight x y _
      (UIntType.binary_shiftRight_uint64Type x y)

/-- Every successful word replay computes the exact result in the header
of any program at any injective naming of the C parameters. -/
theorem runs {f : Name} {vs : List SourceValue} {v : SourceValue}
    (ok : call f vs = some v) : Runs f vs v := by
  unfold call at ok
  split at ok
  · split at ok <;> try contradiction
    cases ok
    subst f
    exact index _
  · rename_i x y
    split at ok
    · subst f
      cases ok
      refine pair x y .uint8 (decide (x < y)).toUInt8 rfl rfl fun p rt ids inj => ?_
      exact UInt64.computes_decLt (inj.ne (by decide +kernel)) x y
    split at ok
    · subst f
      cases ok
      refine pair x y .uint8 (decide (x ≤ y)).toUInt8 rfl rfl fun p rt ids inj => ?_
      exact UInt64.computes_decLe (inj.ne (by decide +kernel)) x y
    split at ok
    · subst f
      cases ok
      refine pair x y .uint8 (decide (x = y)).toUInt8 rfl rfl fun p rt ids inj => ?_
      exact UInt64.computes_decEq (inj.ne (by decide +kernel)) x y
    obtain ⟨op, found, result⟩ := Option.bind_eq_some_iff.mp ok
    have matchesName := List.find?_some found
    have named : op.name = f := beq_iff_eq.mp matchesName
    subst f
    cases result
    exact arithmetic (List.mem_of_find?_eq_some found) x y
  · contradiction

/-- The finite set of primitive names the target replay can use. -/
def wordNames : List Name :=
  [``UInt64.toUSize, ``USize.decLt, ``USize.decLe, ``USize.decEq] ++ operations.map (·.name)

/-- A successful lookup always chooses one of these names. -/
theorem mem_wordNames {f : Name} {vs : List SourceValue} {v : SourceValue}
    (ok : call f vs = some v) : f ∈ wordNames := by
  unfold call at ok
  split at ok
  · split at ok <;> try contradiction
    exact List.mem_append_left _ (List.mem_cons.mpr (.inl (by assumption)))
  · split at ok
    · subst f
      exact List.mem_append_left _ (by simp)
    split at ok
    · subst f
      exact List.mem_append_left _ (by simp)
    split at ok
    · subst f
      exact List.mem_append_left _ (by simp)
    obtain ⟨op, found, _⟩ := Option.bind_eq_some_iff.mp ok
    have matchesName := List.find?_some found
    exact List.mem_append_right _ <| List.mem_map.mpr
      ⟨op, List.mem_of_find?_eq_some found, beq_iff_eq.mp matchesName⟩
  · contradiction

end CertiLean.EndToEnd.CellReplay.SizeWord
