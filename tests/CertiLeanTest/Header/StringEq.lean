/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Tactic.Header.StringEq
import CertiLeanTest.Header.StringSize
import CertiLean.Tactic.Kernel
import CertiLean.Tactic.Axioms

/-!
# NON-VACUITY of `lean_string_eq` and `lean_string_dec_eq`

* `testProgram`: a checked program with the `lean_string_object` composite of
  `CertiLeanTest.Header.StringSize`, the bodies of `lean_to_string`, `lean_string_size`,
  `lean_string_eq` and `lean_string_dec_eq`, and the external `lean_string_eq_cold`;
  `sizeTarget`, `toStringTarget`, `coldTarget`, `eqTarget` and `sizeOffset` are the program
  premises of `StringEq.callReturnsFrom_decEq`.
* `decEq_twoObjects`: from every memory, for every string `text` whose object fits in memory,
  two model allocations of `text` from one literal give two string objects of `text` at two
  different blocks, and `lean_string_dec_eq` of `testProgram` on them returns 1 at the runtime
  that extends every base runtime by the contract of `lean_string_eq_cold`: the objects differ,
  the sizes agree, and the contract answers.
* `decEq_sameObject`: on one string object given twice, it returns 1 without the contract.
* `decEq_twoTexts`: from every memory, for every two strings whose objects fit in memory, the
  model allocations of the two strings, each from its own literal (`exists_literal_preserving`),
  give two string objects on which `lean_string_dec_eq` returns 1 if the strings are equal and 0
  otherwise; the two examples after it take the slow path that answers 0 (`"ab"` and `"ac"`)
  and the size comparison that answers 0 (`"a"` and `"ab"`).
-/

namespace CertiLeanTest.Header.StringEq

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringEqClight
open CertiLean.Source.Claim
open CertiLean.Tactic.Header.StringEq
open CertiLeanTest.Header.StringSize (objectPointer stringComposite)

/-- The identifiers: those of `CertiLeanTest.Header.StringSize.ids` for `lean_to_string` and
`lean_string_size`, then `14` to `22` for `lean_string_eq`, `lean_string_eq_cold`, the
parameters and the temporaries. -/
abbrev ids : Identifiers where
  toIdentifiers := CertiLeanTest.Header.StringSize.ids
  eq := .bit0 (.bit1 (.bit1 .one))
  cold := .bit1 (.bit1 (.bit1 .one))
  first := .bit0 (.bit0 (.bit0 (.bit0 .one)))
  second := .bit1 (.bit0 (.bit0 (.bit0 .one)))
  orTemporary := .bit0 (.bit1 (.bit0 (.bit0 .one)))
  firstSize := .bit1 (.bit1 (.bit0 (.bit0 .one)))
  secondSize := .bit0 (.bit0 (.bit1 (.bit0 .one)))
  coldTemporary := .bit1 (.bit0 (.bit1 (.bit0 .one)))
  decTemporary := .bit0 (.bit1 (.bit1 (.bit0 .one)))

/-- The identifier of `lean_string_dec_eq`, `23`. -/
abbrev decEqId : Clight.Ident := .bit1 (.bit1 (.bit1 (.bit0 .one)))

/-- The program input of `lean_to_string`, `lean_string_size`, `lean_string_eq_cold`,
`lean_string_eq` and `lean_string_dec_eq`. -/
def testInput : Clight.ProgramInput where
  compositeTypes := [stringComposite]
  definitions :=
    [(ids.toString, .function (.internal
        (StringSizeClight.toStringFunction objectPointer ids.toIdentifiers))),
      (ids.size, .function (.internal
        (StringSizeClight.sizeFunction objectPointer ids.toIdentifiers))),
      (ids.cold, .function (.external Contract.stringEqColdEntry.external
        [objectPointer, objectPointer] ScalarClight.boolType Clight.defaultCallingConvention)),
      (ids.eq, .function (.internal (eqFunction objectPointer ids))),
      (decEqId, .function (.internal (decEqFunction objectPointer ids)))]
  publicNames := []
  main := decEqId

/-- The checked program of `testInput`, with its composite environment. -/
def testProgram : CheckedProgram where
  input := testInput
  composites :=
    (buildCompositeEnvironment testInput.compositeTypes).toOption.getD CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- The definition names of `testProgram` are distinct. -/
theorem namesNodup : (testProgram.input.definitions.map Prod.fst).Nodup := by
  decide

/-- The call target of `lean_to_string` in `lean_string_size`. -/
theorem toStringTarget :
    CallTarget testProgram (StringSizeClight.sizeFunction objectPointer ids.toIdentifiers)
      ids.toString (StringSizeClight.toStringFunction objectPointer ids.toIdentifiers) :=
  ⟨namesNodup, .head _, by decide⟩

/-- The call target of `lean_string_size` in `lean_string_eq`. -/
theorem sizeTarget :
    CallTarget testProgram (eqFunction objectPointer ids) ids.size
      (StringSizeClight.sizeFunction objectPointer ids.toIdentifiers) :=
  ⟨namesNodup, .tail _ (.head _), by decide⟩

/-- The external target of `lean_string_eq_cold` in `lean_string_eq`. -/
theorem coldTarget :
    ExternalTarget testProgram (eqFunction objectPointer ids) ids.cold
      Contract.stringEqColdEntry.external [objectPointer, objectPointer] ScalarClight.boolType
      Clight.defaultCallingConvention :=
  ⟨namesNodup, .tail _ (.tail _ (.head _)), by decide⟩

/-- The call target of `lean_string_eq` in `lean_string_dec_eq`. -/
theorem eqTarget :
    CallTarget testProgram (decEqFunction objectPointer ids) ids.eq
      (eqFunction objectPointer ids) :=
  ⟨namesNodup, .tail _ (.tail _ (.tail _ (.head _))), by decide⟩

/-- `m_size` sits at byte 8 of the composite of `testProgram`. -/
theorem sizeOffset :
    FieldLayout.structFieldOffset testProgram.composites ids.stringObject ids.sizeMember =
      some (Offset.ofInt 8, .full) := by
  decide +kernel

/-- A readable byte is a valid pointer (`Mem.valid_pointer` asks for the weakest permission). -/
theorem validPointer_of_readable {memory : Memory.State} {block : Block} {offset : Int}
    (readable : memory.hasPermission .current block offset .readable = true) :
    memory.validPointer block offset = true := by
  unfold Memory.State.validPointer
  unfold Memory.State.hasPermission at readable ⊢
  cases permission : memory.permissionAt .current block offset with
  | none => simp [permission] at readable
  | some actual =>
    simp only [permission] at readable ⊢
    cases actual <;> revert readable <;> decide

/-- The runtime that extends `base` by the contract of `lean_string_eq_cold` at `ghost`. -/
abbrev coldRuntime (base : Runtime.Interface) (ghost : MpzGhost) : Runtime.Interface :=
  externalUnion base (ContractLayer.Call [Contract.stringEqColdEntry] ghost base)

/-- **The satisfiability instance of `callReturnsFrom_decEq`, through the contract.** From every
memory, for every string `text` whose object fits in memory, two model allocations of `text`
from one literal hold two string objects of `text` at two different valid blocks, and there
`lean_string_dec_eq` of `testProgram` returns 1, at the runtime that extends every base runtime
by the contract of `lean_string_eq_cold`. -/
theorem decEq_twoObjects (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State)
    (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (block block' : Block) (stringMemory finalMemory : Memory.State), block ≠ block' ∧
      stringRep.holds stringMemory text (.pointer block Offset.zero) ∧
      stringRep.holds stringMemory text (.pointer block' Offset.zero) ∧
      CallReturnsFrom testProgram (coldRuntime base ghost) (decEqFunction objectPointer ids)
        [.pointer block Offset.zero, .pointer block' Offset.zero] stringMemory finalMemory
        (.int 1) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨_, firstMemory, -, allocated, fresh⟩ := stringAllocationMemory_fresh argumentMemory fits
  have firstPreservation := stringAllocationMemory_preservesExistingBlocks allocated
  have argumentMemory' : LiteralStringArgumentMemory firstMemory
      (.pointer memory.nextBlock Offset.zero) text := by
    obtain ⟨source, same, sourceValid, readback⟩ := argumentMemory
    refine ⟨source, same, firstPreservation.validBlock sourceValid, ?_⟩
    unfold Global.GeneratedStringReadback Global.BytesReadback at readback ⊢
    rw [← firstPreservation.loadBytes sourceValid]
    exact readback
  obtain ⟨_, secondMemory, -, allocated', fresh'⟩ :=
    stringAllocationMemory_fresh argumentMemory' fits
  have secondPreservation := stringAllocationMemory_preservesExistingBlocks allocated'
  have readable := fresh.readable
  have readable' := fresh'.readable
  obtain ⟨holds, block, same, -, valid, -⟩ := fresh
  obtain ⟨holds', block', same', fresh'Block, valid', -⟩ := fresh'
  simp only [Value.pointer.injEq, and_true] at same same'
  subst same same'
  have different : literal.nextBlock ≠ firstMemory.nextBlock := fun equal =>
    fresh'Block (equal ▸ valid)
  have holdsLater :=
    CertiLean.Tactic.Header.StringSize.stringRep_holds_preserved secondPreservation valid holds
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_decEq ids (by decide) (by decide) eqTarget
    sizeTarget toStringTarget coldTarget (Contract.includesOf_stringEqCold base ghost) sizeOffset
    (secondPreservation.validBlock valid) valid'
    (validPointer_preserved secondPreservation valid (validPointer_of_readable readable))
    (validPointer_of_readable readable') holdsLater holds'
  simp only [↓reduceIte] at run
  exact ⟨_, _, secondMemory, finalMemory, different, holdsLater, holds', run⟩

/-- **The same object twice.** From every memory, for every string `text` whose object fits in
memory, on the model allocation of `text` given twice, `lean_string_dec_eq` of `testProgram`
returns 1, at the same runtimes. -/
theorem decEq_sameObject (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State)
    (text : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size) :
    ∃ (block : Block) (stringMemory finalMemory : Memory.State),
      stringRep.holds stringMemory text (.pointer block Offset.zero) ∧
      CallReturnsFrom testProgram (coldRuntime base ghost) (decEqFunction objectPointer ids)
        [.pointer block Offset.zero, .pointer block Offset.zero] stringMemory finalMemory
        (.int 1) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨-, stringMemory, -, -, fresh⟩ := stringAllocationMemory_fresh argumentMemory fits
  have readable := fresh.readable
  obtain ⟨holds, block, same, -, valid, -⟩ := fresh
  simp only [Value.pointer.injEq, and_true] at same
  subst same
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_decEq ids (by decide) (by decide) eqTarget
    sizeTarget toStringTarget coldTarget (Contract.includesOf_stringEqCold base ghost) sizeOffset
    valid valid (validPointer_of_readable readable) (validPointer_of_readable readable) holds
    holds
  simp only [↓reduceIte] at run
  exact ⟨_, stringMemory, finalMemory, holds, run⟩

/-- From every memory, a generated literal of `text` at the next block, in a memory that keeps
every block of the first: the construction of `exists_literalStringArgumentMemory` (a fresh block
that receives the literal's bytes), with the preservation that a second allocation needs. -/
theorem exists_literal_preserving (memory : Memory.State) (text : String) :
    ∃ literal,
      LiteralStringArgumentMemory literal (.pointer memory.nextBlock Offset.zero) text ∧
        memory.PreservesExistingBlocks literal := by
  obtain ⟨literal, stored⟩ :=
    Memory.State.storeBytes_exists_of_rangePermission
      (memory.allocate 0 (Global.generatedStringBytes text).length).1 memory.nextBlock 0
      (Memory.injectBytes (Global.generatedStringBytes text))
      (by simpa [Memory.injectBytes] using
        memory.allocate_rangePermission 0 (Global.generatedStringBytes text).length .writable)
  have frontier : memory.nextBlock.toNat < literal.nextBlock.toNat := by
    rw [Memory.State.nextBlock_storeBytes stored]
    simp only [Memory.State.allocate, FrontendHelpers.positiveSucc_toNat]
    omega
  refine ⟨literal, ⟨memory.nextBlock, rfl, frontier, ?_⟩, Nat.le_of_lt frontier,
    fun block valid => ?_⟩
  · have readback := Memory.State.loadBytes_storeBytes_same stored
    unfold Global.GeneratedStringReadback Global.BytesReadback
    simpa [Memory.injectBytes, Int.ofNat_eq_natCast] using readback
  · have different := memory.validBlock_ne_nextBlock block valid
    exact (memory.allocate_agreesAt_of_ne _ _ block different).trans
      (Memory.State.storeBytes_agreesAt_of_ne different stored)

/-- **Two texts.** From every memory, for every two strings `text` and `text'` whose objects fit
in memory, the model allocations of `text` and then of `text'`, each from its own literal, hold
string objects of the two at two different blocks, and there `lean_string_dec_eq` of
`testProgram` returns 1 if the strings are equal and 0 otherwise, at the runtime that extends
every base runtime by the contract of `lean_string_eq_cold`. -/
theorem decEq_twoTexts (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State)
    (text text' : String) (fits : stringDataOffset + (text.utf8ByteSize + 1) < UInt64.size)
    (fits' : stringDataOffset + (text'.utf8ByteSize + 1) < UInt64.size) :
    ∃ (block block' : Block) (stringMemory finalMemory : Memory.State), block ≠ block' ∧
      stringRep.holds stringMemory text (.pointer block Offset.zero) ∧
      stringRep.holds stringMemory text' (.pointer block' Offset.zero) ∧
      CallReturnsFrom testProgram (coldRuntime base ghost) (decEqFunction objectPointer ids)
        [.pointer block Offset.zero, .pointer block' Offset.zero] stringMemory finalMemory
        (.int (if text = text' then 1 else 0)) := by
  obtain ⟨literal, argumentMemory, -⟩ := exists_literalStringArgumentMemory memory text
  obtain ⟨_, firstMemory, -, allocated, fresh⟩ := stringAllocationMemory_fresh argumentMemory fits
  have firstPreservation := stringAllocationMemory_preservesExistingBlocks allocated
  obtain ⟨literal', argumentMemory', literalPreservation⟩ :=
    exists_literal_preserving firstMemory text'
  obtain ⟨_, secondMemory, -, allocated', fresh'⟩ :=
    stringAllocationMemory_fresh argumentMemory' fits'
  have secondPreservation := stringAllocationMemory_preservesExistingBlocks allocated'
  have readable := fresh.readable
  have readable' := fresh'.readable
  obtain ⟨holds, block, same, -, valid, -⟩ := fresh
  obtain ⟨holds', block', same', fresh'Block, valid', -⟩ := fresh'
  simp only [Value.pointer.injEq, and_true] at same same'
  subst same same'
  have later := literalPreservation.trans secondPreservation
  have different : literal.nextBlock ≠ literal'.nextBlock := fun equal =>
    fresh'Block (equal ▸ literalPreservation.validBlock valid)
  have holdsLater :=
    CertiLean.Tactic.Header.StringSize.stringRep_holds_preserved later valid holds
  obtain ⟨finalMemory, -, run⟩ := callReturnsFrom_decEq ids (by decide) (by decide) eqTarget
    sizeTarget toStringTarget coldTarget (Contract.includesOf_stringEqCold base ghost) sizeOffset
    (later.validBlock valid) valid'
    (validPointer_preserved later valid (validPointer_of_readable readable))
    (validPointer_of_readable readable') holdsLater holds'
  exact ⟨_, _, secondMemory, finalMemory, different, holdsLater, holds', run⟩

/-- **Unequal strings of the same size**: the slow path, where the contract of
`lean_string_eq_cold` answers 0. -/
example (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State) :
    ∃ (block block' : Block) (stringMemory finalMemory : Memory.State),
      stringRep.holds stringMemory "ab" (.pointer block Offset.zero) ∧
      stringRep.holds stringMemory "ac" (.pointer block' Offset.zero) ∧
      CallReturnsFrom testProgram (coldRuntime base ghost) (decEqFunction objectPointer ids)
        [.pointer block Offset.zero, .pointer block' Offset.zero] stringMemory finalMemory
        (.int 0) := by
  obtain ⟨block, block', stringMemory, finalMemory, -, holds, holds', run⟩ :=
    decEq_twoTexts base ghost memory "ab" "ac" (by decide) (by decide)
  exact ⟨block, block', stringMemory, finalMemory, holds, holds', by simpa using run⟩

/-- **Strings of different sizes**: the size comparison answers 0 before the slow path. -/
example (base : Runtime.Interface) (ghost : MpzGhost) (memory : Memory.State) :
    ∃ (block block' : Block) (stringMemory finalMemory : Memory.State),
      stringRep.holds stringMemory "a" (.pointer block Offset.zero) ∧
      stringRep.holds stringMemory "ab" (.pointer block' Offset.zero) ∧
      CallReturnsFrom testProgram (coldRuntime base ghost) (decEqFunction objectPointer ids)
        [.pointer block Offset.zero, .pointer block' Offset.zero] stringMemory finalMemory
        (.int 0) := by
  obtain ⟨block, block', stringMemory, finalMemory, -, holds, holds', run⟩ :=
    decEq_twoTexts base ghost memory "a" "ab" (by decide) (by decide)
  exact ⟨block, block', stringMemory, finalMemory, holds, holds', by simpa using run⟩

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms sizeOffset decEq_twoObjects decEq_sameObject exists_literal_preserving
  decEq_twoTexts callReturnsFrom_eq callReturnsFrom_decEq binary_sameObject
  Contract.includesOf_stringEqCold

end CertiLeanTest.Header.StringEq
