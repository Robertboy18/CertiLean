/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.Utf8Validate.Loop
public import CertiLean.Contract.Rows.Inline.Utf8Validate.Loop

/-!
# The byte-array UTF-8 validation entry

The execution starts at a represented byte array. It is independent
of string validity, the array's spare capacity, and its content.
It returns exactly the Boolean of Lean's `ByteArray.validateUTF8`
and preserves the caller's blocks.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.Utf8Validate

open CertiLean.CompCert.V318 ClightSemantics Concrete Concrete.Runtime
open CertiLean.EmitC ScalarClight
open CertiLean.Runtime.Header.Inline
open CertiLean.Tactic.Certify
open CertiLean.Tactic.Certify.ByteArrayCall (PayloadTie)
open Utf8Position (read_in_frame)
open ObjectBody (object t2 t3 t4)

variable {p : CheckedProgram} {rt : Runtime.Interface} {m : Memory.State}
    {t : TempEnvironment (clightModel p rt)} {block : Block} {xs : ByteArray}

def reader (b : Block) : Reader :=
  declaredParameterValue? code.function.parameters [Value.pointer b Offset.zero]

theorem table_value (within : code.In p) :
    HasValue p rt m (reader block) t table (.pointer block (Offset.ofInt 24)) :=
  .table (.cast (.first ObjectBody.object_same) (fun _ => rfl)) (within.offsets _ (.head _))

theorem size_value (within : code.In p) (input : Buffer m block xs) :
    HasValue p rt m (reader block) t stored (.long (UInt64.ofNat xs.size)) :=
  .field (byte := 8) (.cast (.first ObjectBody.object_same) (fun _ => rfl))
    (within.offsets _ (.tail _ (.head _))) (by decide) rfl input.live input.sizeWord

/-- Every concrete byte array, including empty and malformed inputs. -/
theorem run (within : code.In p) (input : Buffer m block xs) :
    Reads p rt m code.function [.pointer block Offset.zero]
      (.int xs.validateUTF8.toUInt8.toUInt32) := by
  have typed : ∀ par ∈ code.function.parameters, ByValueType par.2 := by
    intro par member
    obtain rfl := List.mem_singleton.mp member
    constructor
  refine reads_of_runs (by decide +kernel) typed rfl ?_
  intro initial locals t mem entry kept
  have frame : FrameMemory p rt locals initial mem (reader block) :=
    FrameMemory.ofFunctionEntry (var := declaredParameterValue? code.function.parameters
      [Value.pointer block Offset.zero]) entry typed ⟨fun _ => rfl, trivial⟩
      member_of_declaredParameterValue?
  exact ⟨mem, .sequence (.setTemp .constLong) <|
    .sequence (.setTemp .constLong) <|
    .sequence (.setTemp (read_in_frame frame kept (table_value within))) <|
    .sequence (.setTemp (read_in_frame frame kept (size_value within input))) <|
    (input.later kept).loop_runs (i := 0) (count := 0) (Nat.zero_le _) (Nat.zero_le _)
      ⟨rfl, rfl, rfl, rfl⟩⟩

def source : Step := fun args s t result =>
  ∃ xs : ByteArray, ∃ v, args = [v] ∧ Represents.Is s xs v ∧ t = s ∧
    result = Word.source xs.validateUTF8

theorem within : source.Within (.calls ByteArray.validateUTF8) := by
  rintro _ _ _ _ _ ⟨xs, _, rfl, holds, rfl, rfl⟩
  exact ⟨xs, _, [], rfl, holds, rfl, rfl⟩

/-- Validation of any represented byte array. There is no valid-encoding
hypothesis, including for arrays ending part way through a character. -/
@[inline_row _root_.ByteArray.validateUTF8]
theorem refines : Refines (.of (.calls ByteArray.validateUTF8) source within)
    (Scalars .byte) code := by
  have sound : code.Sound := ⟨by decide +kernel, by decide +kernel, by simp [code]⟩
  refine refines_of_reads (PayloadTie.keepsPreserveTarget (ScalarArrayCall.held_agrees .byte))
    (fun ⟨_, _, _, _, same, _⟩ => same) ?_ sound.foreign
    (Sample.covers sound.names sound.placed (Sample.held .byte)
      ⟨[.heap 1], _, _, ⟨⟨#[0]⟩, _, rfl, ⟨1, _, rfl, rfl, 1, [0], rfl, rfl⟩, rfl, rfl⟩,
        by passes⟩)
  rintro p rt ids ghost inside _ _ _ s t result
    ⟨xs, _, rfl, ⟨a, o, rfl, found, c, bytes, payload, same⟩, rfl, rfl⟩
    reserved allocation mem vs relation tied related
  cases related with | cons head tail =>
  cases tail
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  change bytes.map id = xs.data.toList at same
  rw [List.map_id] at same
  subst bytes
  have input := Buffer.of_rep (xs := xs) (relation.heapBlockValid found)
    (tied a o found xs.size c _ payload)
  refine ⟨_, run inside input, ?_⟩
  cases xs.validateUTF8 <;> exact ⟨.uint8 _, trivial⟩

end CertiLean.Tactic.Header.Inline.Utf8Validate
