/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Runtime.Contract.StringByteSize

/-!
# NON-VACUITY of the contracts of `lean_string_utf8_byte_size` and `lean_string_length`

From every memory, the model allocation of `"L∃∀N"` from a literal is a string object on which
the models `Contract.stringWordModel 8 1` (the size word) and `Contract.stringWordModel 24 0` (the
length word) return results, which the rules `Contract.StringMeasure String.utf8ByteSize` and
`Contract.StringMeasure String.length` admit with the memory unchanged
(`Contract.stringWord_model` at `Contract.stringSizeWord` and `Contract.stringLengthWord`).
-/

namespace CertiLeanTest.Header.StringByteSize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Claim

/-- The models of `lean_string_utf8_byte_size` and `lean_string_length` answer on the fresh string
object of `"L∃∀N"`, at every memory it is allocated from, and the rules admit their answers with the
memory unchanged. -/
example (memory : Memory.State) :
    ∃ (stringMemory : Memory.State) (x size length : Value),
      stringRep.holds stringMemory "L∃∀N" x ∧
      Contract.stringWordModel 8 1 stringMemory [x] = some size ∧
      Contract.StringMeasure String.utf8ByteSize [x] stringMemory size stringMemory ∧
      Contract.stringWordModel 24 0 stringMemory [x] = some length ∧
      Contract.StringMeasure String.length [x] stringMemory length stringMemory := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory "L∃∀N"
  obtain ⟨-, stringMemory, -, -, fresh⟩ :=
    stringAllocationMemory_fresh argumentMemory (by decide)
  obtain ⟨holds, -⟩ := fresh
  obtain ⟨size, sizeModel, sizeRule⟩ :=
    Contract.stringWord_model Contract.stringSizeWord (stringRep_object holds) (by decide)
  obtain ⟨length, lengthModel, lengthRule⟩ :=
    Contract.stringWord_model Contract.stringLengthWord (stringRep_object holds) (by decide)
  exact ⟨stringMemory, _, size, length, holds, sizeModel, sizeRule, lengthModel, lengthRule⟩

end CertiLeanTest.Header.StringByteSize
