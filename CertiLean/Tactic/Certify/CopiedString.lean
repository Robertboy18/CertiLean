/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.CanonicalAnswer
public import CertiLean.Contract.IntOfNat
public import CertiLean.Tactic.Certify.Route.Arrays

/-! # A new string at the tie of the counted route

The runtime makes a new string in a block of its own (`Contract.TextBlock`). The tie of the counted route accepts
it as a new object. `ForeignCalls.laws` uses this for every call that returns a text.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC CertiLean.EmitC.Simulation

/-- **The counted tie accepts a new string**, for every choice of switches. -/
theorem RouteTie.Fresh.text {ghost : MpzGhost} {need : RouteConfig} {code : Name → Value} {strings : Prop}
    {w : BlockAllocation} {m : Memory.State} {b : Block} {s : String} (made : Contract.TextBlock m b s) :
    Fresh need code strings ghost w (.initialString s) m b true where
  released := fun _ => ReleasedObjects.Fresh.withContainers (containers := false) <|
    .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .string, .inl ⟨rfl, _, _, _, _, rfl⟩⟩))))
  scalarHeaders := by
    rintro _ _ (⟨rfl, -⟩ | ⟨-, _, _, _, _, same⟩ | ⟨-, _, _, same, _⟩) -
    · exact made.header
    · cases same
    · cases same
  stringCaps := fun _ _ _ _ _ _ payload => by cases payload; exact made.area.capacity
  stringAreas := fun _ _ _ _ _ _ _ payload => by cases payload; exact made.area
  others := fun _ _ live => ⟨live,
    (by decide : CertiLean.Runtime.SpecialTag.string.encode < UInt32.size), made.header.tagRead⟩
  reads := fun _ => ⟨nofun, fun _ => ⟨fun _ _ _ _ payload =>
    ⟨s, by cases payload; rfl, CertiLean.Source.Claim.stringRep_object made.text⟩, nofun⟩⟩

end CertiLean.CompCert.V318.Concrete.Runtime
