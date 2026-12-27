/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.Arithmetic
public import CertiLean.Contract.IntOfNat

/-!
# Conversion from a natural payload to a signed payload

The LP64 header passes through small tagged values, builds an MPZ object for
larger tagged naturals, and passes through a natural already stored on the heap.
-/

@[expose] public section

namespace CertiLean.EmitC.NatToInt

open CompCert.V318 Concrete Concrete.Runtime
open Tactic.Header Tactic.Header.Inline Tactic.Header.Inline.Numbers
open Contract.IntOfNat
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement DirectCall

/-- The actual C body at the identifiers of the generated program. -/
def header := NatToIntClight.clight1NatToIntFunction Contract.NatComparison.objectPointer
  lp64Identifiers

/-- The runtime implements the conversion's large tagged case. -/
theorem contracts (p : CheckedProgram) :
    ContractLayer.IncludesOf Contract.layerRegistry
      (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent := by
  have route : ContractLayer.IncludesOf routeContracts
      (chosenBase p MpzGhost.ofExtent) MpzGhost.ofExtent :=
    routeContracts_of_runtimeContracts (ContractLayer.includesOf_chosen _ _ _)
  exact route.mono fun _ listed =>
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ listed))

/-- The extent model can allocate a fresh signed object for every tagged
natural above the positive small-integer limit. -/
private theorem admits {n : Nat} (fits : n < 2 ^ 63) (large : 2 ^ 31 ≤ n)
    (m : Memory.State) :
    ∃ v final, Contract.BigSizeToInt MpzGhost.ofExtent [.long (UInt64.ofNat n)] m v final := by
  have word : (UInt64.ofNat n).toNat = n := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨v, final, allocated⟩ := (extent.ready m).allocates ((UInt64.ofNat n).toNat : Int)
  exact ⟨v, final, _, rfl, by rw [word]; exact large, by rw [word]; exact fits, allocated⟩

/-- The signed reading of an MPZ payload is unchanged by the conversion. -/
private theorem largeRead {n : Nat} {m : Memory.State} {b : Block} (large : 2 ^ 31 ≤ n)
    (read : MpzGhost.ofExtent.mpzOf m b = some (n : Int)) :
    MpzGhost.ofExtent.intOf m (.pointer b .zero) = some (n : Int) := by
  have big : ¬ Source.Model.IntSmall (n : Int) := by unfold Source.Model.IntSmall; omega
  simp [MpzGhost.intOf, read, big]

/-- A tagged input is either already a small integer or gives rise to a
new signed payload. The result survives the end of the caller's frame. -/
theorem tagged {p : CheckedProgram} (slice : Slice p lp64Identifiers)
    {m body : Memory.State} (enter : m.PreservesExistingBlocks body)
    {n : Nat} (fits : n < 2 ^ 63) :
    Arithmetic.Outcome p header [.long (taggedWord n)] m body int (n : Int) := by
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase p MpzGhost.ofExtent) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  obtain ⟨v, exit, kept, small, large, tr, run⟩ := tagged_callReturn slice scalar (contracts p)
    extent.framed fits body (fun h later _ => admits fits h later)
  have result : ReturnsInt MpzGhost.ofExtent body (n : Int) exit v := by
    by_cases h : n < 2 ^ 31
    · rw [small h]
      have bound : Source.Model.IntSmall (n : Int) := by unfold Source.Model.IntSmall; omega
      have payload : Source.Model.intPayload (n : Int) = n := by
        unfold Source.Model.intPayload
        rw [Int.emod_eq_of_lt (by omega) (by omega)]
        simp
      exact ⟨by simpa only [payload] using
        Contract.IntArith.intOf_tagged MpzGhost.ofExtent exit bound, fun nh => (nh bound).elim⟩
    · obtain ⟨b, rfl, above, below, read, count, writable⟩ := large (Nat.le_of_not_gt h)
      exact ⟨largeRead (Nat.le_of_not_gt h) read, fun _ => ⟨b, rfl, above, below, count, writable⟩⟩
  exact ⟨exit, v, kept.outside _, Contract.NatComparison.cast_of_read (c := .intEq) result.1,
    fun _ leaves => (result.leaves extent.framed enter leaves).1,
    fun _ _ _ _ _ => ⟨tr, run _ _ _ _ _⟩⟩

/-- Every Lean natural is covered, including the entire region where
natural and integer scalar representations differ. -/
theorem total {i : Closing.Input} {l : Layout} {s : Slots 1} {fs}
    (ok : Checked i l s (.internal header) fs) (slice : Slice i.program lp64Identifiers)
    (n : Nat) {B : Type} (view : B → Int) (inj : Function.Injective view) (result : B)
    (eqn : view result = Int.ofNat n) :
    Arithmetic.Computes i nat [n] s int view inj result := by
  refine Arithmetic.total ok view inj result
    (fun read => NatArithBig.castedValue_of_natOf Program.GeneratedMainInlineHeader.identifiers
      read) ?_
  intro m vs body args enter
  rw [eqn]
  obtain _ | ⟨x, _ | _⟩ := vs
  · cases args
  case cons.cons => cases args with | cons _ more => cases more
  have arg : Reads nat MpzGhost.ofExtent m x n := by cases args; assumption
  have read : MpzGhost.ofExtent.natOf m x = some n := arg.value
  rcases Contract.NatComparison.natOf_shape read with ⟨w, rfl, odd, -⟩ | ⟨b, rfl⟩
  · obtain ⟨fits, rfl⟩ := Contract.NatArith.tagged_of_natOf odd read
    exact tagged slice enter fits
  have scalar : IsScalarRuntimeLayer.Includes (chosenBase i.program MpzGhost.ofExtent) :=
    ((DataRuntimeIncludes.dataRuntime _ _ _).lift _).isScalar
  obtain ⟨exit, kept, tr, run⟩ := heap_callReturn slice scalar b body
  refine ⟨exit, .pointer b .zero, kept.outside _, fun _ => rfl, ?_,
    fun _ _ _ _ _ => ⟨tr, run _ _ _ _ _⟩⟩
  intro final leaves
  obtain ⟨large, payload⟩ := NatArithRun.mpzOf_of_natOf read
  have valid := (arg.live b .zero rfl).2.1
  exact largeRead (Nat.le_trans (by decide) large)
    ((extent.framed.agrees (leaves.agrees b (.inl valid))).trans
      ((extent.framed.agrees ((enter.trans kept).agrees b valid)).trans payload))

end CertiLean.EmitC.NatToInt
