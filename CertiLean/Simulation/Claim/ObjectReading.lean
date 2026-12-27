/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Claim.Fresh

/-!
# What the ties of the array route ask of an array and a string object

The ties of the array route (`Tactic.Certify.ArrayCall.ArrayTie`,
`Tactic.Certify.StringCall.StringTie`) say that the objects of a source heap are C objects of
`lean.h`. `ObjectReading` is how strictly:

* `ObjectReading.strict`, the only instance, so the reading of a statement that names none and has
  no other instance in scope: every array is writable and every string has `m_cs_sz = 0`, as the
  objects that the allocation functions make;
* `ObjectReading.constant`: an array without a count may lie in read-only memory, as the
  `static const` array literals of generated C do, and a string may have any `m_cs_sz`, as one in a
  compacted region has.

The laws of the ties hold in both readings and take the reading as an instance argument.
-/

@[expose] public section

namespace CertiLean

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim

/-- How strictly the ties of the array route read an array and a string object. -/
class ObjectReading where
  /-- Whether an array object without a count (`RefCount.uncounted`) may lie in read-only memory:
  when false, its size word and slots are writable, as those of every other array. -/
  readOnly : Prop
  /-- The representation of a string object. -/
  strings : MemRep String
  /-- A string object as `lean_mk_string_unchecked` makes it is one. -/
  ofRep : ∀ {memory text v}, stringRep.holds memory text v → strings.holds memory text v
  /-- It is a string object of `lean.h`, the domain of the contracts that read strings. -/
  object : ∀ {memory text v}, strings.holds memory text v → stringObjectRep.holds memory text v
  /-- It reads the object from byte 4 on (`stringRepAt_transfer`). -/
  transfer : ∀ {memory later : Memory.State} {block : Block} {text : String},
    (∀ (chunk : Clight.MemoryChunk) (offset : Int), 4 ≤ offset →
      later.load chunk block offset = memory.load chunk block offset) →
    later.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int) =
      memory.loadBytes block (stringDataOffset : Int) (text.utf8ByteSize : Int) →
    strings.holds memory text (.pointer block Offset.zero) →
    strings.holds later text (.pointer block Offset.zero)

/-- Every array is writable and every string has `m_cs_sz = 0`: the reading of a statement that
names none and has no other instance in scope. -/
instance ObjectReading.strict : ObjectReading where
  readOnly := False
  strings := stringRep
  ofRep := id
  object := stringRep_object
  transfer load bytes holds := stringRep_iff.mpr (stringRepAt_transfer load bytes
    (stringRep_iff.mp holds))

/-- An array without a count may lie in read-only memory, and a string may have any `m_cs_sz`. -/
abbrev ObjectReading.constant : ObjectReading where
  readOnly := True
  strings := stringObjectRep
  ofRep := stringRep_object
  object := id
  transfer := stringRepAt_transfer

end CertiLean
