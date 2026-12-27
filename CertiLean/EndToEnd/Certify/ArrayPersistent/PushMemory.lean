/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Contract.Array.Empty
public import CertiLean.EndToEnd.Certify.ArrayPersistent.Copy

/-!
# Fresh array after a persistent push

A persistent input needs readable fields and slots. It can be a read-only static.
The returned array has an exclusive count, a writable header and slots, and extends
the original memory with precisely the pushed sequence.
-/

@[expose] public section

namespace CertiLean.Tactic.Certify.ArrayCall.PersistentPush

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Source.Claim
open Contract

/-- The input fields, slots and persistent words needed by a copying push. -/
structure Readable (m : Memory.State) (b : Block) (capacity : Nat) (xs : List Value) : Prop where
  valid : m.validBlock b
  zero : DecRef.CountAt m b Offset.zero 0
  fields : ArrayFields m b xs.length capacity
  slots : ArraySlots m b xs
  words : ∀ x ∈ xs, Word m x

variable {m n : Memory.State} {b : Block} {capacity : Nat} {xs : List Value}

/-- The old array and any static variables remain available after the call.
The new count can be cleared by the subsequent publication walk. -/
theorem Readable.push (a : Readable m b capacity xs) {x : Value} (object : Canonical x)
    (fits : arrayDataOffset + 8 * pushCapacity xs.length capacity < UInt64.size) :
    ∃ n, ArrayPushCopy [.pointer b Offset.zero, x] m (.pointer m.nextBlock Offset.zero) n ∧
      m.PreservesExistingBlocks n ∧ n.validBlock m.nextBlock ∧
      n.validAccess .int32 m.nextBlock 0 .writable = true ∧
      ArrayBlock n m.nextBlock (.singleThreaded 1) (xs.length + 1)
        (pushCapacity xs.length capacity) (xs ++ [x]) := by
  have shared : ¬ DecRef.CountAt m b Offset.zero 1 := fun one =>
    absurd (a.zero.unique one) (by decide)
  obtain ⟨n, call, -, array, slots⟩ := ArrayPushCopy.exists_beside a.valid a.fields a.slots
    (fun one => absurd one shared) object fits
    (.inr ⟨shared, m, Word.increments a.words, .keptDrop a.valid
      ⟨0, 0, a.zero, CertiLean.Runtime.RcModel.decRef_zero, .inl ⟨rfl, rfl⟩⟩⟩)
  exact ⟨n, call, array.transition.preservesExistingBlocks, array.transition.freshBlockValid,
    array.countWritable, array.fields, by simp, slots fun y member => (a.words y member).canonical,
    fun _ => array.writable, fun _ => array.one⟩

end CertiLean.Tactic.Certify.ArrayCall.PersistentPush
