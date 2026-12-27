/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Rows.StringSize
public import CertiLean.Runtime.Header.Inline.ArraySizeDefinitions
public import CertiLean.Source.Claim.ArrayRep

/-!
# The execution of `lean_array_get_size` on every array object

`ArraySizeClight.getSizeFunction` is the Clight body of `lean_array_get_size`, transcribed from
`lean.h` together with its callees `lean_array_size` and `lean_to_array`
(`StringSizeClight.sizeFunction` and `StringSizeClight.toStringFunction` at the array
identifiers). This module runs it on an array object in the memory form `arrayRep E` and proves
the returned value.

* `callReturnsFrom_getSize`: for every element representation `E` and every list `xs` that an
  array object at a valid block represents, `lean_array_get_size` returns
  `taggedWord xs.length`, that is `lean_box(lean_array_size(a))`, and preserves every existing
  block.
* `callReturnsFrom_getSize_small`: below `2 ^ 63` the returned word is the scalar object of
  `xs.length` for every `MpzGhost` reading.

## Scope

The theorems hold for every checked program whose global environment resolves the three calls
to these bodies and whose `lean_array_object` layout puts `m_size` at byte 8. The memory form
bounds `24 + 8 * capacity < 2 ^ 64`, so `m_size` is the length exactly.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.ArraySize

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime (MpzGhost)
open CertiLean.Runtime.Header.Inline
open CertiLean.EmitC
open CertiLean.EmitC.StringSizeClight (Identifiers sizeFunction toStringFunction)
open CertiLean.EmitC.ArraySizeClight
open CertiLean.Source.Claim (MemRep arrayRep arrayDataOffset)
open CertiLean.Tactic.Header.StringSize (callReturnsFrom_sizeWord objectPointer_declarationTypeBEq)

variable {program : CheckedProgram} {runtime : Concrete.Runtime.Interface}

/-- The LP64 `lean_object *`. -/
local notation "objectPointer" =>
  InitializationHeaderClight.objectPointerType LP64ClightContext.context

/-- **`lean_array_get_size` on every array object.** In every program whose `lean_array_size` at
`ids.size` is `StringSizeClight.sizeFunction`, whose `lean_to_array` at `ids.toString` is
`StringSizeClight.toStringFunction` and whose `lean_box` at `ids.box` is the Clight1 `lean_box`
of LP64 (`CallTarget`s), and whose composite environment places `m_size` of `lean_array_object`
(`ids.stringObject`, `ids.sizeMember`) at byte 8 (`sizeOffset`), the call of the Clight1
`lean_array_get_size` (`ArraySizeClight.getSizeFunction`, lean.h:1086-1088) on an array object
that represents `xs` by `arrayRep E` at a valid block returns `lean_box(xs.length)`, the word
`taggedWord xs.length`, in a memory that preserves the blocks of the calling memory, for every
element representation `E`. The word is the scalar object of `xs.length` only below `2 ^ 63`
(`callReturnsFrom_getSize_small`). -/
theorem callReturnsFrom_getSize {B : Type} {E : MemRep B} (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (sizeTarget : CallTarget program (getSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids))
    (toArrayTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (boxTarget : CallTarget program (getSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {xs : List B}
    (holds : (arrayRep E).holds memory xs (.pointer block Offset.zero)) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (getSizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory
        (.long (Concrete.Runtime.taggedWord xs.length)) := by
  obtain ⟨block', capacity, -, same, ⟨-, sizeWord, -, le, fits⟩, -⟩ := holds
  obtain rfl : block = block' := by simpa using same
  have small : xs.length < UInt64.size := by unfold arrayDataOffset at fits; omega
  have read : declaredParameterValue? (V := (clightModel program runtime).Value)
      [(ids.string, objectPointer)] [.pointer block Offset.zero] ids.string objectPointer =
        some (.pointer block Offset.zero) :=
    declaredParameterValue?_cons_self [] [] objectPointer_declarationTypeBEq
  have derivation : ∀ locals : LocalEnvironment (clightModel program runtime),
      CallsReturnFrom program runtime (getSizeFunction objectPointer ids) locals
        (getSizeFunction objectPointer ids).body []
        (fun later var _ => var = declaredParameterValue? [(ids.string, objectPointer)]
          [.pointer block Offset.zero] ∧ memory.PreservesExistingBlocks later)
        (.long (Concrete.Runtime.taggedWord xs.length)) := by
    intro locals
    refine .sequence (.sequence (.sequence (.next (.call sizeTarget
      (S' := fun _ _ temps => temps ids.firstTemporary = some (.long (UInt64.ofNat xs.length)))
      (fun later var temps ⟨reader, preservation⟩ => ?_) (.next (.call boxTarget
        (S' := fun _ _ temps => temps ids.secondTemporary =
          some (.long (Concrete.Runtime.taggedWord xs.length)))
        (fun later var temps temporary => ?_)
        (.next (.tail fun later var temps temporary => ?_))))))))
    · subst reader
      obtain ⟨callMemory, callPreservation, call⟩ :=
        callReturnsFrom_sizeWord ids toArrayTarget sizeOffset (preservation.validBlock valid)
          (by rw [← preservation.load valid]; exact sizeWord)
      refine ⟨[.pointer block Offset.zero], _, callMemory, ?_, callPreservation, call, ?_⟩
      · show evalArgs? _ _ _ _ [.variable ids.string objectPointer] [objectPointer] = _
        simp only [evalArgs?, evalExpr?, read]
        rfl
      · simp [TempEnvironment.set]
    · obtain ⟨boxMemory, boxPreservation, boxCall⟩ :=
        (Bool.computes_box (program := program) (runtime := runtime) boxIds
          (UInt64.ofNat xs.length)).callReturnsFrom later
      refine ⟨[.long (UInt64.ofNat xs.length)], _, boxMemory, ?_, boxPreservation, boxCall, ?_⟩
      · show evalArgs? _ _ _ _ [.tempVariable ids.firstTemporary ScalarClight.uint64Type]
          [ScalarClight.uint64Type] = _
        simp only [evalArgs?, evalExpr?, temporary]
        rfl
      · simp only [TempEnvironment.set, ↓reduceIte]
        rw [UInt64.toNat_ofNat_of_lt' small]
    · simp only [execStmt?, evalExpr?, temporary]
      rfl
  obtain ⟨finalMemory, outside, run⟩ := callReturnsFrom_of_callsReturnOwned_at
    (function := getSizeFunction objectPointer ids) (arguments := [.pointer block Offset.zero])
    (var := declaredParameterValue? [(ids.string, objectPointer)] [.pointer block Offset.zero])
    (fun _ => False) (by simp [getSizeFunction])
    (fun _ member => by cases List.mem_singleton.mp member; exact .pointer _ _) rfl
    ⟨fun _ => rfl, trivial⟩ (fun h => .inl (member_of_declaredParameterValue? h)) memory
    (fun _ outside => outside.elim) fun {locals _ _} entry =>
      ⟨_, ⟨rfl, Memory.functionEntry_preservesExistingBlocks program runtime entry⟩,
        (derivation locals).callsReturnOwned _⟩
  exact ⟨finalMemory, .mk outside.frontierMonotone fun block valid =>
    outside.agrees block valid not_false, run⟩

/-- **`lean_array_get_size` returns the scalar object of the length, below `2 ^ 63`.** Under the
premises of `callReturnsFrom_getSize`, on an array object that represents `xs` with
`xs.length < 2 ^ 63` (`Source.Model.bound`), the returned word `taggedWord xs.length` is the
scalar object of `xs.length`: every ghost reads it as that number in every memory
(`MpzGhost.natOf`). -/
theorem callReturnsFrom_getSize_small {B : Type} {E : MemRep B} (ids : Identifiers)
    (boxIds : InitializationHeaderClight.Identifiers)
    (sizeTarget : CallTarget program (getSizeFunction objectPointer ids) ids.size
      (sizeFunction objectPointer ids))
    (toArrayTarget : CallTarget program (sizeFunction objectPointer ids) ids.toString
      (toStringFunction objectPointer ids))
    (boxTarget : CallTarget program (getSizeFunction objectPointer ids) ids.box
      (Clight1.InitializationHeader.boxFunction LP64ClightContext.context boxIds))
    (sizeOffset : FieldLayout.structFieldOffset program.composites ids.stringObject
      ids.sizeMember = some (Offset.ofInt 8, .full))
    {memory : Memory.State} {block : Block} (valid : memory.validBlock block) {xs : List B}
    (holds : (arrayRep E).holds memory xs (.pointer block Offset.zero))
    (small : xs.length < Source.Model.bound) :
    ∃ finalMemory, memory.PreservesExistingBlocks finalMemory ∧
      CallReturnsFrom program runtime (getSizeFunction objectPointer ids)
        [.pointer block Offset.zero] memory finalMemory
        (.long (Concrete.Runtime.taggedWord xs.length)) ∧
      ∀ (ghost : MpzGhost) (later : Memory.State),
        ghost.natOf later (.long (Concrete.Runtime.taggedWord xs.length)) = some xs.length :=
  let ⟨finalMemory, preservation, run⟩ :=
    callReturnsFrom_getSize ids boxIds sizeTarget toArrayTarget boxTarget sizeOffset valid holds
  ⟨finalMemory, preservation, run, fun ghost later => MpzGhost.natOf_taggedWord ghost later small⟩

end CertiLean.Tactic.Header.ArraySize
