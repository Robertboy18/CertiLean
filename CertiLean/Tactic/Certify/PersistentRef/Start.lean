/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Tactic.Certify.LiveRoot.Placement
public import CertiLean.Tactic.Certify.PersistentRef.Place

/-! # Starting from a checked heap without persistent references

The check visits every address below the proved source frontier, including
objects unreachable from the root. Unrelated objects may be persistent
and counted references may already exist.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.PersistentRef

open Lean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime

/-- Skip empty addresses, counted objects and non-reference payloads. -/
def noSlots (s : CertiLean.Runtime.State) : Bool :=
  (List.range s.next).all fun a =>
    match s.heap a with
    | none => true
    | some o => match o.header.references, o.payload with
      | .uncounted, .ref (some _) => false
      | _, _ => true

/-- Every live object lies below the checked bound. -/
theorem noSlots_sound {w : BlockAllocation} {s : CertiLean.Runtime.State} {m : Memory.State}
    {need : RouteNeeds} {codes : Name → Value} {strings : Prop} {reserved : Block → Prop}
    (ok : noSlots s = true) (held : HeapHeld need codes strings reserved w s m) : Slots w s m := by
  intro a o found persistent old full
  have safe := List.all_eq_true.mp ok a
    (List.mem_range.mpr (held.wellFormed.heapBelowNext _ _ found))
  simp only [found, persistent, full] at safe
  cases safe

/-- Full persistent references appearing during placement retain writable
payloads. The original heap check is performed by kernel evaluation. -/
def placement {need : RouteNeeds} (drops : need.drops = true) (cells : need.cells = true) :
    LiveRoot.Placement need where
  check := noSlots
  holds := Slots
  realize := fun safe held => (noSlots_sound safe held).place held drops cells
  store := by
    intro _ _ _ _ _ _ _ _ _ slots held inside store
    exact slots.frame held fun _ _ outside =>
      Memory.State.store_agreesAt_of_ne (fun eq => outside (eq.symm ▸ inside)) store

end CertiLean.Tactic.Certify.PersistentRef
