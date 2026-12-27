module

public import CertiLean.Tactic.Certify.Route.Object

/-!
# Heap updates that keep the entry table of digits

A block extension determines the address map and the two frontiers. Use the entry table for the
whole execution. The three projections of `later.withDigits allocation.digits` are definitionally
those of `later`. Check new objects against this same table, since the digits of a new big number
can have a different meaning in an unrelated table.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean CertiLean CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete

variable {need : RouteNeeds} {strings : Prop} {code : Name → Value} {reserved : Block → Prop}
  {allocation later : BlockAllocation} {state laterState : CertiLean.Runtime.State}
  {memory laterMemory : Memory.State} {block : Block} {object : CertiLean.Runtime.HeapObject}

/-- A preserved object keeps its representation under any block extension with the entry digits. -/
theorem ObjectHeld.transportWithDigits (held : ObjectHeld need code strings allocation object memory block)
    (extension : allocation.Extends later)
    (frontier : memory.nextBlock.toNat ≤ laterMemory.nextBlock.toNat)
    (agreement : memory.AgreesAt laterMemory block) :
    ObjectHeld need code strings (later.withDigits allocation.digits) object laterMemory block :=
  held.transport (later := later.withDigits allocation.digits) extension rfl frontier agreement

/-- A heap update may specify only the later block layout. Preserved objects retain their digit
readings, and changed objects use the same table as the entry heap. -/
theorem HeapHeld.stepWithDigits (held : HeapHeld need code strings reserved allocation state memory)
    (extension : allocation.Extends later) (sourceNext : laterState.next = later.sourceNext)
    (targetNext : laterMemory.nextBlock = later.targetNext)
    (wellFormed : laterState.WellFormed RuntimeLimits.lean64)
    (objects : ∀ address object, laterState.heap address = some object →
      state.heap address = some object ∧
          memory.AgreesAt laterMemory (allocation.embedding address) ∨
        ObjectHeld need code strings (later.withDigits allocation.digits) object laterMemory
          (later.embedding address)) :
    HeapHeld need code strings reserved (later.withDigits allocation.digits) laterState laterMemory :=
  held.step (later := later.withDigits allocation.digits) extension rfl sourceNext targetNext
    wellFormed objects

/-- One allocation preserves the held heap when the new object is represented with the entry
digits at its block in the later layout. -/
theorem HeapHeld.allocateWithDigits (held : HeapHeld need code strings reserved allocation state memory)
    (valid : object.Valid RuntimeLimits.lean64) (extension : allocation.Extends later)
    (sourceNext : state.next + 1 = later.sourceNext)
    (targetNext : laterMemory.nextBlock = later.targetNext)
    (kept : memory.PreservesExistingBlocks laterMemory)
    (new : ObjectHeld need code strings (later.withDigits allocation.digits) object laterMemory
      (later.embedding state.next)) :
    HeapHeld need code strings reserved (later.withDigits allocation.digits)
      (state.allocate object).1 laterMemory :=
  held.allocate (later := later.withDigits allocation.digits) valid extension rfl sourceNext targetNext
    kept new

end CertiLean.CompCert.V318.Concrete.Runtime
