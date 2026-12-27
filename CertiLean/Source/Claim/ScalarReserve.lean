/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim.ArrayRep
public import CertiLean.Source.Claim.ScalarArray

/-!
# Empty scalar arrays

The initializer allocates a header and space for the requested number of elements.
Its live prefix is empty. The tagged capacity and the byte extent must both fit.
-/

@[expose] public section

open Lean CertiLean.Runtime

namespace CertiLean.Source.Model

namespace ScalarKind

/-- The first capacity that cannot fit in a successful LP64 call. For bytes the tag
is the tighter bound. For doubles the header and the eight-byte slots must fit too. -/
def capacityLimit : ScalarKind → Nat
  | .byte => bound
  | .float => (UInt64.size - Claim.arrayDataOffset) / 8

/-- Every accepted capacity can be unboxed and multiplied by the element width
without overflow, including the header and capacity word. -/
theorem capacity_fits {kind : ScalarKind} {c : Nat} (small : c < kind.capacityLimit) :
    c < bound ∧ Claim.arrayDataOffset + kind.offset c < UInt64.size := by
  cases kind with
  | byte =>
    change c < 9223372036854775808 at small
    exact ⟨small, by change 24 + c < 18446744073709551616; omega⟩
  | float =>
    change c < 2305843009213693949 at small
    change c < 9223372036854775808 ∧ 24 + 8 * c < 18446744073709551616
    omega

/-- One reference, the unmarked width in the header, and no live elements. -/
def empty (kind : ScalarKind) (c : Nat) : HeapObject :=
  ⟨⟨.singleThreaded 1, SpecialTag.scalarArray.encode, kind.width⟩, .scalarArray kind.width 0 c []⟩

end ScalarKind

/-- A call with one tagged argument, a checked domain and a single fresh result.
The old heap is unchanged at every occupied address. -/
def Allocate (allowed : Nat → Prop) (make : Nat → HeapObject)
    (vs : List Value) (s t : State) (r : Value) : Prop :=
  ∃ c, allowed c ∧ vs = [.tagged c] ∧ t = (s.allocate (make c)).1 ∧ r = .heap s.next

/-- The argument determines the allocation even for calls where it only encodes unit. -/
theorem Allocate.unique {allowed make vs s t u r q} (one : Allocate allowed make vs s t r)
    (two : Allocate allowed make vs s u q) : t = u ∧ r = q := by
  obtain ⟨c, _, rfl, rfl, rfl⟩ := one
  obtain ⟨d, _, eq, rfl, rfl⟩ := two
  obtain rfl : c = d := by simpa using eq
  exact ⟨rfl, rfl⟩

/-- The returning branch of `emptyWithCapacity` introduces no initialized data slots. -/
def ScalarKind.Reserve (kind : ScalarKind) :=
  Allocate (· < kind.capacityLimit) kind.empty

end CertiLean.Source.Model
