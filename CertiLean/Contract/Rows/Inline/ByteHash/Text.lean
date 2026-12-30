/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public meta import CertiLean.Contract.Rows.Inline.ByteHash.Objects
public import CertiLean.Contract.Rows.Inline.ByteHash.Objects
public import CertiLean.Contract.Rows.Inline.Strings
public import CertiLean.Contract.Rows.Inline.Step
import all Init.Prelude

/-!
# Hashing UTF-8 bytes of a represented string

`String.hash` is opaque in Lean. Its explicit source step returns the
byte hash with seed 11. The memory proof uses the existing string
representation, including its trailing byte. A zero within the UTF-8
text is hashed like any other byte.
-/

@[expose] public section

namespace CertiLean.Tactic.Header.Inline.ByteHash

open CertiLean.CompCert.V318 Concrete Concrete.Runtime
open CertiLean.Runtime.Header.Inline
open CertiLean.Source.Claim (stringObjectRep)

variable {m : Memory.State} {block : Block} {text : _root_.String}

/-- The text is accessed through the unsigned-char pointer of the
shared hash function. No sign extension is applied to its bytes. -/
theorem unsigned_byte (holds : stringObjectRep.holds m text (.pointer block Offset.zero))
    {i : Nat} {x : UInt8} (at_i : text.toUTF8.data.toList[i]? = some x) :
    m.load .int8Unsigned block (Int.ofNat (32 + i)) = some (.int x.toUInt32) := by
  obtain ⟨_, same, _, _, _, _, _, data, _⟩ := holds
  cases same
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp at_i
  have one := Memory.State.loadBytes_of_loadBytes_sub data (skip := i) (count := 1)
    (by simpa [Nat.succ_le_iff] using inside)
  have cells : ((Memory.injectBytes text.toUTF8.data.toList).drop i).take 1 =
      [.byte x] := by
    rw [Memory.injectBytes, ← List.map_drop, ← List.map_take, List.drop_eq_getElem_cons inside,
      value]
    rfl
  rw [cells] at one
  exact (Memory.State.load_of_loadBytes (chunk := .int8Unsigned) one
    (by simp [Memory.aligned, Memory.chunkAlignment])).trans (congrArg some (Memory.decode_byte _))

/-- Even when the string is empty, the storage of the trailing NUL
makes the pointer comparison valid. -/
theorem string_region (holds : stringObjectRep.holds m text (.pointer block Offset.zero)) :
    Region m block 32 text.toUTF8.data.toList := by
  have h := (ObjectBody.size_load holds).2
  have len : text.toUTF8.data.toList.length = text.utf8ByteSize := by simp
  refine ⟨by decide, by omega, ?_, fun _ _ => unsigned_byte holds⟩
  unfold Memory.State.weakValidPointer
  rw [Bool.or_eq_true]
  left
  by_cases zero : text.utf8ByteSize = 0
  · obtain ⟨_, same, _, _, _, _, _, _, endByte⟩ := holds
    cases same
    rw [zero] at endByte
    exact validPointer_of_load endByte (by decide)
  · have inside : 0 < text.toUTF8.data.toList.length := by omega
    exact validPointer_of_load (unsigned_byte holds (List.getElem?_eq_getElem inside)) (by decide)

def stringStep : Step :=
  fun args s t result => ∃ x : _root_.String, ∃ v, args = [v] ∧ Represents.Is s x v ∧
    t = s ∧ result = .scalar (.uint64 (hashBytes x.toUTF8.data.toList 11))

/-- Every represented string, with the terminal NUL excluded. -/
@[inline_row _root_.String.hash]
theorem string_refines :
    Refines (.given ``_root_.String.hash stringStep) Objects Buffer.text.code := by
  have sound : Buffer.text.code.Sound :=
    ⟨by decide +kernel, by decide +kernel, by simp [Buffer.code]⟩
  refine refines_of_reads objects_keep (fun ⟨_, _, _, _, same, _⟩ => same) ?_ sound.foreign
    (Sample.covers sound.names sound.placed Sample.tied
      ⟨[.heap 3], _, _, ⟨"a", _, rfl, ⟨3, _, rfl, rfl, _, _, _, rfl⟩, rfl, rfl⟩, by passes⟩)
  rintro p rt ids ghost within _ _ _ s t result
    ⟨x, v, rfl, ⟨a, o, rfl, found, _, _, _, payload⟩, rfl, rfl⟩
    reserved w mem vs relation tied related
  cases related with | cons head tail =>
  cases tail
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp head
  have holds := String.string_holds tied found payload
  have load := (ObjectBody.size_load holds).1
  have len : x.toUTF8.data.toList.length = x.utf8ByteSize := by simp
  rw [← len] at load
  exact ⟨_, Buffer.text.reads within (relation.heapBlockValid found) load (string_region holds),
    .uint64 _, trivial⟩

end CertiLean.Tactic.Header.Inline.ByteHash
