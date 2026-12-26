/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Fresh.Bytes
import CertiLean.Tactic.Certify.CopiedString

/-! # Preserving the counted heap relation for fresh strings and byte arrays -/

namespace CertiLean.CompCert.V318.Concrete.Runtime.RouteTie

open Lean CertiLean.EmitC
open CertiLean.Source.Model (FreshBytesOp)
open CertiLean.Tactic.Certify.FreshBytes

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {base : BlockAllocation}

/-- Both layouts have a releasable header and no outgoing object references. -/
theorem keepsBytes (framed : ghost.Framed) :
    KeepsAllocation New (WithCounts 0 (RouteTie need code strings ghost base)) := by
  apply ((CountsReady.keepsAllocation 0).and (keepsAllocationWith framed true)).mono
  rintro w o m b ⟨op, t, rfl, made⟩
  refine ⟨.one (by unfold FreshBytesOp.object; split <;> rfl) made.count made.writable, ?_⟩
  unfold FreshBytesOp.object
  split
  · rename_i eq
    obtain ⟨tag, header, held⟩ := made.bytes eq
    have buf := made.buffer eq
    exact {
      released := fun _ => ReleasedObjects.Fresh.withContainers (containers := false) <|
        .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .scalarArray,
          .inr (.inl ⟨rfl, _, _, _, _, rfl⟩)⟩))))
      scalarHeaders := by
        rintro _ _ (⟨_, _, _, _, _, e⟩ | ⟨rfl, -⟩ | ⟨_, _, _, e, _⟩) -
        · cases e
        · exact header
        · cases e
      others := fun _ _ _ => tag
      byteArrays := fun _ _ _ _ payload => by cases payload; exact held
      byteSpace := fun _ _ _ _ payload => by
        cases payload
        exact ⟨buf.tag, buf.capacity, buf.fits⟩
      byteOwner := fun _ _ _ _ _ payload => by
        cases payload
        exact ⟨buf.allocation (by decide), buf.free (by decide), buf.write (by decide)⟩ }
  · rename_i ne
    obtain ⟨tmp, allocated, source, rfl, alloc, held, same⟩ := made.text ne
    exact acceptsCopy alloc held same

def hasFreshBytes (need : RouteConfig) : FreshBytesOp → Bool
  | .decimal => true
  | .chars => need.drops
  | .encode => need.drops && need.arrays
  | .decode => need.drops && need.bytes

/-- The decimal case needs no input tie. The constructor fields for a list
already belong to the state relation. Only the conversions read scalar objects. -/
theorem freshBytesLaws {op : FreshBytesOp} (framed : ghost.Framed)
    (on : hasFreshBytes need op = true) (used : op = .encode → strings) :
    Laws op (WithCounts 0 (RouteTie need code strings ghost.headed base)) where
  keeps := keepsBytes framed.headed
  releases := fun ne => releasesObjects framed (by
    cases op <;> simp_all [hasFreshBytes])
  strings := by
    rintro rfl _ _ _ held
    exact ((held.2.reads (Bool.and_eq_true_iff.mp on).2).2 (used rfl)).1
  bytes := by
    rintro rfl _ _ _ held
    exact held.2.byteArrays (Bool.and_eq_true_iff.mp on).2

end CertiLean.CompCert.V318.Concrete.Runtime.RouteTie
