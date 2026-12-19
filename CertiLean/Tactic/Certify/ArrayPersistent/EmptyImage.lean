/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.EndToEnd.Closing.StaticReadWorld
import CertiLean.Tactic.Certify.ArrayPersistent.PushWorld
import CertiLean.Tactic.Certify.ArrayPersistent.StaticEmpty

/-! # A checked static empty array in the source heap and the emitted program -/

namespace CertiLean.EndToEnd.Closing

open Lean
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Tactic.Certify.ArrayCall.PersistentPush

/-- Source view for operations that read a persistent empty array. -/
def emptyArrayState (allocation : BlockAllocation) :=
  GroundStatics.initialSourceOf allocation.sourceNext fun _ =>
    (CertiLean.Source.Model.arrayObject 0 []).withReferences .uncounted

/-- Reuse the singleton placement and its zero count. The array primitive
separately checks the array layout and contents of the pointer it consumes. -/
theorem StaticTableWorld.asEmptyArray {program : CheckedProgram} {name : Name}
    {id : Clight.Ident} {cells} {memory : Memory.State} {reserved : Block → Prop}
    {allocation : BlockAllocation} {address : Name → SourceAddress}
    (world : StaticTableWorld program name id cells memory reserved allocation address) :
    AllocationStateRelation dispatcherIds reserved allocation (emptyArrayState allocation) memory ∧
    CountsReady 0 allocation (emptyArrayState allocation) memory := by
  constructor
  · apply AllocationStateRelation.ofInitialObjects world.relation.avoidsReserved
      world.relation.targetNext_eq.symm
    · intro a below
      exact CertiLean.Runtime.HeapObject.withReferences_valid _ _
        (CertiLean.Source.Model.ArrayOp.arrayObject_valid (Nat.zero_le _) (by simp [CertiLean.Runtime.allObjectValues])) trivial
    · intro a below vs us bs payload
      cases payload
  · intro a o lookup
    by_cases h : a < allocation.sourceNext
    · unfold emptyArrayState at lookup
      rw [GroundStatics.initialSourceOf_heap h] at lookup
      cases lookup
      obtain ⟨rc, load, encoded⟩ := (world.counts a (CertiLean.Runtime.HeapObject.groundString "")
        (GroundStatics.initialSource_heap (text := fun _ => "") h)).1
      exact ⟨⟨rc, load, encoded⟩, trivial, fun nz => (nz rfl).elim⟩
    · simp [emptyArrayState, GroundStatics.initialSourceOf, h] at lookup


/-- The object address is that of the actual ground pointer load. Its header and capacity
are established from the backing global, including when the object is read-only. -/
theorem StaticTableWorld.emptyImage {input : Input} {name : Name} {symbol : String}
    {cells} {m : Memory.State} {reserved : Block → Prop}
    {w : BlockAllocation} {address : Name → SourceAddress}
    (world : StaticTableWorld input.program name (LP64ClightContext.sourceIdentifier symbol)
      cells m reserved w address)
    (initialized : Global.initialMemory input.program.input = some m)
    (checked : emptyPointer input.programCertificate.surfaceUnit.items symbol = true) :
    Image w (emptyArrayState w) m (address name) 0 [] := by
  obtain ⟨_, sym, _, below, load⟩ :=
    world.placed (name, LP64ClightContext.sourceIdentifier symbol) (List.mem_singleton_self _)
  have array := emptyPointer_readable input.programCertificate initialized checked sym load
  exact ⟨GroundStatics.initialSourceOf_heap below, (fun _ h => nomatch h),
    [], array, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

end CertiLean.EndToEnd.Closing
