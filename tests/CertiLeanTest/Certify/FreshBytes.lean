/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify
import CertiLean.Tactic.Axioms

/-! # Certificates for freshly allocated byte objects -/

namespace CertiLeanTest.Certify.FreshBytes

open CertiLean.Source.Model
open CertiLean.CompCert.V318.Concrete.Runtime

/-- info: #assert_axioms: checked 9, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms CertiLean.Tactic.Certify.FreshBytes.callsRefineAt
  CertiLean.Tactic.Certify.StringTests.callsRefineAt RouteTie.freshBytesLaws
  FreshBytesOp.Step.unique StringTestOp.Step.unique
  Contract.FreshBytes.array_exists Contract.FreshBytes.decimal Contract.FreshBytes.emptyList
  Contract.StringTests.exists_call

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms Contract.FreshBytes.exists_call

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
