/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.Route.Arrays
public import CertiLean.Tactic.Certify.String.PushCall

/-! # String writes at the tie of the counted route -/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime.RouteTie

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (stringRep stringObjectRep)
open CertiLean.Source.Model (stringObject StringAt)

variable {need : RouteConfig} {code : Name → Value} {strings : Prop} {ghost : MpzGhost}
  {entry allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State}

/-- A written string with one reference meets every part of the tie. -/
theorem Fresh.writtenString {block : Block} {text : String} {cap : Nat}
    (held : StringBlock memory block text cap) :
    Fresh need code strings ghost allocation (stringObject text cap) memory block where
  released := fun _ =>
    .of_cascades (.inr (.inr (.inr (.inl ⟨rfl, .string, .inl ⟨rfl, _, _, _, _, rfl⟩⟩))))
  scalarHeaders := by
    rintro _ _ (⟨rfl, -⟩ | ⟨-, _, _, _, _, same⟩ | ⟨-, _, _, same, _⟩) -
    · exact held.header
    · cases same
    · cases same
  stringCaps := fun _ _ _ _ _ _ payload => by cases payload; exact held.cap
  stringAreas := fun _ _ _ _ _ _ _ payload => by
    cases payload
    obtain ⟨_, eq, _, header, _⟩ := id held.rep
    cases eq
    exact ⟨held.fits, header, held.cap, held.writable⟩
  others := fun _ _ valid => ⟨valid, (by decide : CertiLean.Runtime.SpecialTag.string.encode < UInt32.size), held.header.tagRead⟩
  reads := fun _ =>
    ⟨nofun, fun _ => ⟨fun _ _ _ _ payload =>
      ⟨text, by cases payload; rfl, CertiLean.Source.Claim.stringRep_object held.rep⟩, nofun⟩⟩

/-- Read the bytes of any borrowed string, including a static. -/
theorem readsString (tied : RouteTie need code strings ghost entry allocation state memory)
    (arrays : need.arrays = true) (used : strings) {a : SourceAddress} {text : String}
    (source : StringAt state text (.heap a)) :
    stringObjectRep.holds memory text (.pointer (allocation.embedding a) Offset.zero) := by
  obtain ⟨_, _, _, _, _, eq, found, payload⟩ := source
  cases eq
  obtain ⟨_, bytes, holds⟩ := ((tied.reads arrays).2 used).1 _ _ _ _ _ _ found payload
  cases CertiLean.Runtime.stringRuntimeBytes_inj.mp bytes
  exact holds

/-- The write laws need release, string reads and writable storage. -/
theorem stringWriteLaws (framed : ghost.Framed) (drops : need.drops = true)
    (arrays : need.arrays = true) (writing : need.stringWrites = true) (used : strings) :
    StringWriteLaws (Fresh need code strings ghost) (RouteTie need code strings ghost entry) where
  reads := fun tied => tied.readsString arrays used
  capacity := fun tied found payload =>
    tied.stringCaps drops writing _ _ found nofun _ _ _ _ payload
  area := by
    intro world s m a o text cap held below found payload counted
    have area := held.2.stringAreas drops writing _ _ found (fun _ => counted) _ _ _ _ payload
    have header := held.2.scalarHeaders drops _ _ .string found
      (.inl ⟨rfl, _, _, _, _, payload⟩) (fun _ => counted) below
    exact ⟨area, header⟩
  new := Fresh.writtenString
  allocation := keepsAllocation framed
  replacement := keepsReplacement framed false
  decrement := by intro ids; exact (step (projectionIds := ids) framed).decrement (ids := ids)
  release := by intro ids; exact (step (projectionIds := ids) framed).release (ids := ids)

end CertiLean.CompCert.V318.Concrete.Runtime.RouteTie
