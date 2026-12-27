/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Certify.StringCall
public import CertiLean.Contract.StepsTo
public import CertiLean.Contract.String.Extract
public import CertiLean.Simulation.Claim.StringData
public import CertiLean.Source.Claim.ArrayCall
public import CertiLean.Tactic.Certify.Array.WriteCall

/-!
# The calls that make a string

`lean_string_utf8_extract_fast` and `lean_string_utf8_extract` allocate a string with one reference:
the bytes of a string between two positions. This file proves that their contract refines the source
allocation, at every tie that has the laws of strings (`StringLaws`).

* `StringLaws fresh good`: the tie `good` has every string of the heap at its block, it survives an
  allocation at the condition `fresh`, and a string that the runtime makes has this condition.
* `StringLaws.extract`: **the string between two positions** of `String.extract`,
  `String.Pos.Raw.extract` and `String.Internal.extract`, which have one step in the source.

All results hold for every world, state, memory, tie, string and pair of positions.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Source.Claim (stringRep)
open CertiLean.Source.Model (ArrayOp)
open CertiLean.Tactic.Certify.StringCall (StringTie)

/-- **A new string meets the condition of the counts**: `lean_alloc_string` leaves one reference,
and the count can be written. -/
theorem CountsReady.Fresh.newString {allocation : BlockAllocation} {memory later : Memory.State}
    {text : String} {source : Block} {offset : Int} {count length : Nat}
    (made : stringAllocationMemory memory source offset count length = some later) :
    CountsReady.Fresh 0 allocation (CertiLean.Runtime.HeapObject.initialString text) later
      memory.nextBlock :=
  .one rfl
    (by
      unfold DecRef.CountAt
      rw [show (1 : Int32).toUInt32 = Word32.one by decide]
      exact (stringAllocationMemory_headerReads made).1)
    (CertiLean.Source.Claim.stringAllocationMemory_countWritable made)

/-- **The laws of strings at the tie `good`.**

* `held`: every string of the heap is a string object at its block (`StringTie`).
* `allocation`: the tie survives an allocation of an object that has the condition `fresh`.
* `new`: the string that an allocation of the runtime leaves at the next block has this
  condition. -/
structure StringLaws [ObjectReading]
    (fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop)
    (good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop where
  held : ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State} {memory : Memory.State},
    good allocation state memory → StringTie allocation state memory
  allocation : KeepsAllocation fresh good
  new : ∀ {allocation : BlockAllocation} {memory later : Memory.State} {text : String}
    {source : Block} {offset : Int} {count length : Nat},
    stringAllocationMemory memory source offset count length = some later →
      stringRep.holds later text (.pointer memory.nextBlock Offset.zero) →
        fresh allocation (CertiLean.Runtime.HeapObject.initialString text) later memory.nextBlock

/-- A tie with the laws of strings has them beside the counts too: a new string has one reference,
and its count can be written. -/
theorem StringLaws.withCounts [ObjectReading]
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : StringLaws fresh good) :
    StringLaws
      (fun allocation object memory block =>
        CountsReady.Fresh 0 allocation object memory block ∧ fresh allocation object memory block)
      (WithCounts 0 good) where
  held := fun tied => laws.held tied.2
  allocation := (CountsReady.keepsAllocation 0).and laws.allocation
  new := fun made holds => ⟨.newString made, laws.new made holds⟩

/-- **The contract of `lean_string_utf8_extract_fast` and `lean_string_utf8_extract` refines the
allocation of the string between two positions.** -/
theorem StringLaws.extract [ObjectReading]
    {fresh : BlockAllocation → CertiLean.Runtime.HeapObject → Memory.State → Block → Prop}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (laws : StringLaws fresh good) {ids : ProjectionHeaderClight.Identifiers}
    {arguments : List CertiLean.Runtime.Value} {state later : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (step : ArrayOp.Step .extract arguments state later result) :
    RuleRefines good ids Contract.StringExtractFast arguments state later
      result := by
  intro reserved allocation memory words relation held reservedValid related
  obtain ⟨address, object, size, capacity, length, bytes, text, first, last, rfl, found, payload,
    encoded, smallFirst, smallLast, start, stop, rfl, rfl, allocated⟩ := step
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj allocated
  cases related with
  | cons head tail =>
    cases tail with
    | cons second tail =>
      cases tail with
      | cons third tail =>
        cases tail
        obtain ⟨-, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
        obtain ⟨-, rfl⟩ := second.bound_of_tagged
        obtain ⟨-, rfl⟩ := third.bound_of_tagged
        obtain ⟨other, same, holds⟩ :=
          laws.held held address object size capacity length bytes found payload
        obtain rfl : other = text :=
          CertiLean.Runtime.stringRuntimeBytes_inj.mp (same.trans encoded.symm)
        have holds := ObjectReading.object holds
        have valid := relation.heapBlockValid found
        obtain ⟨laterMemory, made⟩ := Contract.stringExtractFast_memory start stop holds valid
        obtain ⟨steps, pointer⟩ := StepsTo.allocate laws.allocation relation held reservedValid
          (CertiLean.Runtime.HeapObject.initialString_valid _)
          (fun _ _ _ => by simp [CertiLean.Runtime.HeapObject.initialString])
          (stringAllocationMemory_objectAllocationMemory made)
          (laws.new made (Contract.stringExtractFast_fresh holds valid made).1)
        exact ⟨_, _, laterMemory, ⟨_, other, start, stop, rfl, holds, valid, smallFirst, smallLast,
          made, rfl⟩, steps, pointer⟩

end CertiLean.CompCert.V318.Concrete.Runtime
