/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Certify

/-!
# Scalar array contracts

The compiled accessors must drop exactly the proof and preserve the index convention.
-/

namespace CertiLeanTest.Certify.ScalarArray

/-- A word index selects a byte. -/
def byte (a : @& ByteArray) (i : USize) (h : i.toNat < a.size) : UInt8 := a.uget i h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean byte

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.ByteArrayCallRefines byte.certified.program
    byte.certified.function byte.certified.declaration byte.certified.code :=
  byte.certified.refines

/-- The size counts elements, each eight bytes long. -/
def count (a : @& FloatArray) : Nat := a.size

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean count

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.FloatCallRefines count.certified.program
    count.certified.function count.certified.declaration count.certified.code :=
  count.certified.refines

open CertiLean.EmitC in
/-- For each representable array, the result counts its elements, including the empty case. -/
example (xs : FloatArray) :
    ObjectMeasure.Returned.Computes count.certified.input ⟨1, [0], rfl, by decide, rfl⟩
      ((ObjectMeasure.Returned.inspect count.certified.function 0 []).get (by decide +kernel))
      .floats xs id Function.injective_id (count xs) :=
  count.certified.total xs

/-- A tagged index selects a double. -/
def boxed (a : @& FloatArray) (i : @& Nat) (h : i < a.size) : Float := a.get i h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean boxed

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.FloatCallRefines boxed.certified.program
    boxed.certified.function boxed.certified.declaration boxed.certified.code :=
  boxed.certified.refines

/-- A word index selects a double. -/
def word (a : @& FloatArray) (i : USize) (h : i.toNat < a.size) : Float := a.uget i h

/-- info: #assert_axioms: checked 1, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean word

/-- The published statement preserves the read table and the original declaration. -/
example : CertiLean.EndToEnd.FloatCallRefines word.certified.program
    word.certified.function word.certified.declaration word.certified.code :=
  word.certified.refines

open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime.Contract

/- The registration must be visible to a client importing the ordinary checker. -/
run_cmd do
  unless (registeredFunctions (← Lean.getEnv)).contains ``FloatArray.push do
    throwError "missing FloatArray.push contract"

/-- Every sequence of pushes has the bits of Lean's list conversion. -/
example {xs : List Float} {m out : Memory.State} {p v : Value} {c : Nat}
    (start : ScalarArray.ArrayAt .float m p [] c)
    (calls : ScalarArray.Appends .float (xs.map Float.toBits) m p out v) :
    CertiLean.Source.Model.ScalarKind.float.rep.holds out
      (xs.toFloatArray.data.toList.map Float.toBits) v :=
  (ScalarArray.toFloatArray start calls).data

/-- A size word with the same bits cannot replace the unboxed double argument. -/
example (ghost : Runtime.MpzGhost) (m out : Memory.State) (p v : Value) (bits : UInt64) :
    ¬floatArrayPushEntry.rule ghost [p, .long bits] m v out := by
  rintro ⟨_, _, _, _, _, bad, -⟩
  cases bad

end CertiLeanTest.Certify.ScalarArray
