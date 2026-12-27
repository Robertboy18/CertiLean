/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.EndToEnd.Closing.Static.Tie

/-! # Byte-array storage at a certified static world -/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EmitC.ToClight

/-- At the actual initial memory, read back the packed header and capacity of each
byte array. The weaker description of a static by itself need not have these loads.
There are no malloc or write permissions to prove for a persistent object. -/
theorem StaticWorld.writerTie {input : Closing.Input} {codes : Name → Value}
    {plan : StaticPlan} {allocation : BlockAllocation} {memory : Memory.State}
    (world : StaticWorld input.program.input input.programCertificate.surfaceUnit.items
      codes plan allocation memory)
    (initialized : Global.initialMemory input.program.input = some memory)
    (need : RouteConfig) (strings : Prop) (ghost : MpzGhost) :
    RouteTie need codes strings ghost allocation allocation plan.state memory := by
  refine { world.routeTie need.toRouteNeeds strings ghost with
    byteOwner := ?_, byteSpace := ?_ }
  · intro _ source obj found _ n c xs payload
    obtain ⟨below, rfl⟩ := world.lookup found
    obtain ⟨pos, member, rfl⟩ := StaticPlan.exists_address world.sound.nodup
      (world.sourceNext_eq ▸ below)
    obtain ⟨definition, shape, static⟩ := world.sound.statics pos member
    obtain ⟨item, read⟩ := static.of?_eq world.sound.table_eq
    obtain ⟨_, symbol⟩ := world.linked pos member definition static.definition_eq
    rw [StaticPlan.object_address member static.shape_eq] at payload
    have sound := static.sound
    cases StaticShape.reads_of? read with
    | @byteArray initializer h bytes type_eq initializer_eq object_eq conditions =>
      cases payload
      obtain ⟨_, _, identifier, target, _, _, carrier, _, capacity, _⟩ :=
        input.programCertificate.groundByteArrayObject_readback initialized item type_eq
          initializer_eq object_eq
      cases identifier
      cases symbol.symm.trans target
      obtain ⟨_, width, tag⟩ := conditions
      rw [ObjectHeader.carrier_eq (header := h) (GroundObject.header_fits object_eq), tag, width]
        at carrier
      exact ⟨⟨Int.ofNat h.compactSize, carrier⟩, capacity, sound⟩
    | _ => cases payload
  · intro _ source obj found counted
    obtain ⟨below, rfl⟩ := world.lookup found
    exact absurd (world.held source below).uncounted (counted rfl)

end CertiLean.EndToEnd
