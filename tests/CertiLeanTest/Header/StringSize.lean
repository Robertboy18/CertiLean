/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Header.StringSize
import CertiLean.Runtime.Contract.StringEq
import CertiLean.Tactic.Kernel
import CertiLeanTest.Header.Int64SintSmall
import CertiLean.Tactic.Axioms

/-!
# NON-VACUITY of `lean_string_utf8_byte_size` and of the contract of `lean_string_eq_cold`

* `testProgram`: a checked program with a `lean_string_object` composite whose `m_size` sits at
  byte 8 (the header as one 64-bit word, then `m_size`, `m_capacity` and `m_length`), the bodies
  of `lean_to_string`, `lean_string_size`, the Clight1 `lean_box` of LP64 and
  `lean_string_utf8_byte_size`; `sizeTarget`, `toStringTarget`, `boxTarget` and `sizeOffset` are
  the program premises of `StringSize.callReturnsFrom_byteSize`.
* `byteSize_returns`: from every memory, for every string below `2 ^ 63` bytes, the model
  allocation of the string as a literal holds a string object at a valid block, and
  `lean_string_utf8_byte_size` of `testProgram` returns the scalar object of its byte size there,
  at every runtime; `byteSize_hi` is the instance `"hi"`, whose byte size is 2.
* `stringEqCold_same`: from every memory, on the string object of every string allocated as a
  literal, given twice, the external `lean_string_eq_cold` of the runtime extended by its
  contract returns the C `bool` 1 with the memory unchanged, which the model implementation
  computes.
-/

namespace CertiLeanTest.Header.StringSize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight
open CertiLean.Source.Claim
open CertiLean.Tactic.Header.StringSize
open CertiLeanTest.Header.Int64SintSmall (boxIds)

/-- The LP64 `lean_object *`. -/
abbrev objectPointer : Clight.CType :=
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- The identifiers of the three functions and their variables: `lean_box` at the identifier of
the Clight1 `lean_box` of `boxIds`, the others `1` to `9` without `4`. -/
abbrev ids : Identifiers where
  toString := .one
  size := .bit0 .one
  box := boxIds.box
  stringObject := .bit1 .one
  sizeMember := .bit1 (.bit0 .one)
  object := .bit0 (.bit1 .one)
  string := .bit1 (.bit1 .one)
  firstTemporary := .bit0 (.bit0 (.bit0 .one))
  secondTemporary := .bit1 (.bit0 (.bit0 .one))

/-- The identifier of `lean_string_utf8_byte_size`, `10`. -/
abbrev byteSizeId : Clight.Ident := .bit0 (.bit1 (.bit0 .one))

/-- The other members of the string composite: the header word, `m_capacity` and `m_length`,
`11` to `13`. -/
abbrev headerMember : Clight.Ident := .bit1 (.bit1 (.bit0 .one))
@[inherit_doc headerMember] abbrev capacityMember : Clight.Ident := .bit0 (.bit0 (.bit1 .one))
@[inherit_doc headerMember] abbrev lengthMember : Clight.Ident := .bit1 (.bit0 (.bit1 .one))

/-- The composite `lean_string_object` of the test: the 8 header bytes as one 64-bit word, then
`m_size`, `m_capacity` and `m_length`, each a 64-bit word. -/
def stringComposite : Clight.CompositeDefinition where
  name := ids.stringObject
  kind := .struct
  members := [.plain headerMember uint64Type, .plain ids.sizeMember uint64Type,
    .plain capacityMember uint64Type, .plain lengthMember uint64Type]
  attr := Clight.noAttr

/-- The program input of `lean_to_string`, `lean_string_size`, the Clight1 `lean_box` of LP64 and
`lean_string_utf8_byte_size`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := [stringComposite]
  definitions :=
    [(ids.toString, .function (.internal (toStringFunction objectPointer ids))),
      (ids.size, .function (.internal (sizeFunction objectPointer ids))),
      (ids.box, .function (.internal
        (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))),
      (byteSizeId, .function (.internal (byteSizeFunction objectPointer ids)))]
  publicNames := []
  main := byteSizeId

/-- The checked program of `testInput`, with its composite environment. -/
def testProgram : CheckedProgram where
  input := testInput
  composites :=
    (buildCompositeEnvironment testInput.compositeTypes).toOption.getD CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- The definition names of `testProgram` are distinct. -/
theorem namesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The call target of `lean_string_size` in `lean_string_utf8_byte_size`. -/
theorem sizeTarget :
    CallTarget testProgram (byteSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids) :=
  ⟨namesNodup, .tail _ (.head _), by decide⟩

/-- The call target of `lean_to_string` in `lean_string_size`. -/
theorem toStringTarget :
    CallTarget testProgram (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids) :=
  ⟨namesNodup, .head _, by decide⟩

/-- The call target of `lean_box` in `lean_string_utf8_byte_size`. -/
theorem boxTarget :
    CallTarget testProgram (byteSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds) :=
  ⟨namesNodup, .tail _ (.tail _ (.head _)), by decide⟩

/-- `m_size` sits at byte 8 of the composite of `testProgram`. -/
theorem sizeOffset :
    FieldLayout.structFieldOffset testProgram.composites ids.stringObject ids.sizeMember =
      some (Offset.ofInt 8, .full) := by
  decide +kernel

/-- **The satisfiability instance of `callReturnsFrom_byteSize_small`.** From every memory, for
every string `text` below `2 ^ 63` bytes, the model allocation of `text` as a literal holds the
string object `text` at the offset 0 of a valid block, and there `lean_string_utf8_byte_size` of
`testProgram` returns the scalar object of `text.utf8ByteSize`, at every runtime. -/
theorem byteSize_returns (runtime : Runtime.Interface) (memory : Memory.State) (text : String)
    (small : text.utf8ByteSize < CertiLean.Source.Model.bound) :
    ∃ (block : Block) (stringMemory finalMemory : Memory.State),
      stringRep.holds stringMemory text (.pointer block Offset.zero) ∧
      stringMemory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom testProgram runtime (byteSizeFunction objectPointer ids)
        [.pointer block Offset.zero] stringMemory finalMemory
        (.long (taggedWord text.utf8ByteSize)) ∧
      ∀ (ghost : MpzGhost) (later : Memory.State),
        ghost.natOf later (.long (taggedWord text.utf8ByteSize)) = some text.utf8ByteSize := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  have fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size := by
    have bound : CertiLean.Source.Model.bound = 2 ^ 63 := rfl
    simp only [stringDataOffset, UInt64.size]
    omega
  obtain ⟨-, stringMemory, -, -, holds, block, same, -, valid, -⟩ :=
    stringAllocationMemory_fresh argumentMemory fits
  rw [same] at holds
  obtain ⟨finalMemory, preservation, run, scalar⟩ :=
    callReturnsFrom_byteSize_small ids boxIds sizeTarget toStringTarget boxTarget sizeOffset valid
      holds small
  exact ⟨block, stringMemory, finalMemory, holds, preservation, run, scalar⟩

/-- The instance `"hi"`: `lean_string_utf8_byte_size` returns `lean_box(2)`. -/
theorem byteSize_hi (runtime : Runtime.Interface) (memory : Memory.State) :
    ∃ (block : Block) (stringMemory finalMemory : Memory.State),
      stringRep.holds stringMemory "hi" (.pointer block Offset.zero) ∧
      CallReturnsFrom testProgram runtime (byteSizeFunction objectPointer ids)
        [.pointer block Offset.zero] stringMemory finalMemory (.long (taggedWord 2)) := by
  obtain ⟨block, stringMemory, finalMemory, holds, -, run, -⟩ :=
    byteSize_returns runtime memory "hi" (by decide)
  have byteCount : "hi".utf8ByteSize = 2 := by decide
  rw [byteCount] at run
  exact ⟨block, stringMemory, finalMemory, holds, run⟩

/-- **A call of the contract of `lean_string_eq_cold`.** From every memory, for every string
`text` whose object fits in memory, the model allocation of `text` as a literal holds its string
object, and on that object given twice the external `lean_string_eq_cold` of `base` extended by
the contract returns the C `bool` 1 with the memory unchanged, which `stringEqColdModel`
computes. -/
theorem stringEqCold_same (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State)
    (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (stringMemory : Memory.State) (string : Value),
      stringRep.holds stringMemory text string ∧
      Contract.stringEqColdModel stringMemory [string, string] = some (.int 1) ∧
      (externalUnion base (ContractLayer.Call [Contract.stringEqColdEntry] ghost base)).externalCall
        Contract.stringEqColdEntry.external [string, string] stringMemory base.emptyTrace (.int 1)
        stringMemory := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨-, stringMemory, -, -, holds, -⟩ := stringAllocationMemory_fresh argumentMemory fits
  have object := stringRep_object holds
  obtain ⟨result, model, call⟩ :=
    Contract.externalCall_stringEqCold base ghost object object rfl
  obtain ⟨result', model', rule⟩ := Contract.stringEqCold_model object object rfl
  obtain rfl : result' = result := Option.some.inj (model'.symm.trans model)
  have one : result' = .int 1 := by simpa using rule.result_eq object object
  subst one
  exact ⟨stringMemory, _, holds, model, call⟩

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sizeOffset byteSize_returns byteSize_hi stringEqCold_same
  callReturnsFrom_byteSize callReturnsFrom_byteSize_small Contract.stringEqCold_model
  Contract.externalCall_stringEqCold Contract.StringEqCold.det

end CertiLeanTest.Header.StringSize
