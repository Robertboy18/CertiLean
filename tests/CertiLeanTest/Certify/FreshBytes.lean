/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Axioms

/-! # Certificates for freshly allocated byte objects -/

namespace CertiLeanTest.Certify.FreshBytes

open CertiLean.CompCert.V318
open CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms CertiLean.Tactic.Certify.FreshBytes.callsRefineAt
  CertiLean.Tactic.Certify.StringTests.callsRefineAt RouteTie.freshBytesLaws
  FreshBytesOp.Step.unique StringTestOp.Step.unique
  Contract.Returned.reserved Contract.FreshBytes.decimal Contract.FreshBytes.emptyList
  Contract.StringTests.exists_call

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Contract.FreshBytes.exists_call

section Copied

open CertiLean.CompCert.V318.Concrete CertiLean.Source.Claim CertiLean.EmitC
open Contract.FreshBytes (Call)

variable (ghost : MpzGhost) {m : Memory.State} {t : String}

/-- **The contract admits what `lean_string_of_usize` does**: it copies the digits, which are a C string, into a new
string and allocates no other object. -/
theorem decimal_copied {n : UInt64} {source : Value}
    (fits : stringDataOffset + ((USize.repr n.toUSize).utf8ByteSize + 1) < UInt64.size)
    (digits : LiteralStringArgumentMemory m source (USize.repr n.toUSize)) :
    ∃ out, Call .decimal ghost [.long n] m (.pointer m.nextBlock Offset.zero) out ∧
      out.nextBlock = FrontendHelpers.positiveSucc m.nextBlock :=
  have ⟨_, out, _, made, copied, _⟩ := stringAllocationMemory_fresh digits fits
  ⟨out, ⟨_, _, m, out, rfl, ⟨n, rfl, rfl⟩, fits, rfl, .copied made copied, rfl⟩,
    (stringAllocationMemory_objectAllocationMemory made).nextBlock⟩

/-- **The contract admits what `lean_string_from_utf8_unchecked` does**: it copies the bytes behind the header of the
array, at offset 24, into a new string and allocates no other object. The array here is persistent, so the release
of the argument changes nothing. -/
theorem decode_copied {b : Block} (live : m.validBlock b) (persistent : DecRef.CountAt m b Offset.zero 0)
    (fits : stringDataOffset + (t.utf8ByteSize + 1) < UInt64.size)
    (read : byteArrayRep.holds m t.toByteArray.data.toList (.pointer b Offset.zero))
    (bytes : m.loadBytes b 24 (t.utf8ByteSize : Int) = some (Memory.injectBytes t.toUTF8.data.toList)) :
    ∃ out, Call .decode ghost [.pointer b Offset.zero] m (.pointer m.nextBlock Offset.zero) out ∧
      out.nextBlock = FrontendHelpers.positiveSucc m.nextBlock := by
  obtain ⟨out, made⟩ := exists_stringAllocationMemory fits live bytes t.length
  have transition := stringAllocationMemory_objectAllocationMemory made
  obtain ⟨-, header, size, capacity, length⟩ := stringAllocationMemory_headerReads made
  have room : t.utf8ByteSize + 1 ≤ (UInt64.ofNat (t.utf8ByteSize + 1)).toNat := by
    unfold stringDataOffset at fits
    rw [UInt64.toNat_ofNat_of_lt' (by omega)]
    exact Nat.le_refl _
  have copied : stringRep.holds out t (.pointer m.nextBlock Offset.zero) :=
    ⟨_, rfl, fits, header, size, ⟨_, capacity, room⟩, length,
      (stringAllocationMemory_dataRead made live).trans bytes, stringAllocationMemory_terminatorRead made⟩
  refine ⟨out, ⟨_, t, m, out, rfl, read, fits, rfl, .copied made copied, .inr ⟨b, rfl, .persistent ?_⟩⟩,
    transition.nextBlock⟩
  unfold DecRef.CountAt
  rw [← (transition.preservesExistingBlocks.agrees b live).load]
  exact persistent

#assert_axioms decimal_copied decode_copied

end Copied

/-- Decimal formatting has no reference-count or read requirements. -/
example (need : RouteNeeds) : RouteTie.hasFreshBytes need .decimal = true := rfl

/-- A tagged scalar cannot pass for a byte array with a proof of validity. -/
example (state later : CertiLean.Runtime.State) (proof result : CertiLean.Runtime.Value) :
    ¬ FreshBytesOp.Step .decode [.tagged 0, proof] state later result := by
  rintro ⟨_, _, _, _, eq, -, ⟨_, _, _, _, rfl, -⟩, -⟩
  cases eq

def decimal (n : USize) := USize.repr n
def fromChars (cs : List Char) := String.ofList cs
def encode (s : String) := s.toByteArray
def decode (a : ByteArray) (h : a.IsValidUTF8) := String.ofByteArray a h
def shared (s : String) := (s, s.toByteArray)
def valid (s : String) (i : String.Pos.Raw) := i.isValid s
def order (s t : String) := String.compare s t
def less (s t : String) := decide (s < t)

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean decimal
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean fromChars
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean encode
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean decode
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean shared
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean valid
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean order
/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean less

end CertiLeanTest.Certify.FreshBytes
