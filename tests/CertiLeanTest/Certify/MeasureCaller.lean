/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.Array.DecidableEq
import Init.Data.ByteArray.Basic
import Init.Data.FloatArray.Basic
import Lean.Data.Position
import Lean.Meta.Diagnostics

/-!
# Numeric operations on measured lengths

Exercise each external representation, the two source result types of
emptiness tests, and a projected array length consumed by subtraction.
-/

namespace CertiLean.Tactic.MeasureCallerTests

open EmitC Header.Inline
open CompCert.V318.Concrete.Runtime (MpzGhost)

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Array.isEmpty

example {α : Type u} (xs : Array α) :
    ObjectMeasure.Computes Array.isEmpty.certified.input
      ((ObjectMeasure.inspect Array.isEmpty.certified.function 1 none false).get
        (by decide +kernel)) .array xs.size BinaryTest.answer xs.isEmpty :=
  Array.isEmpty.certified.total xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Array.instDecidableEmpEqImpl

example {α : Type u} (xs : Array α) :
    ObjectMeasure.Computes Array.instDecidableEmpEqImpl.certified.input
      ((ObjectMeasure.inspect Array.instDecidableEmpEqImpl.certified.function 1 none false).get
        (by decide +kernel)) .array xs.size BinaryTest.answer
      (@decide (#[] = xs) (Array.instDecidableEmpEqImpl xs)) :=
  Array.instDecidableEmpEqImpl.certified.total xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ByteArray.isEmpty

example (xs : ByteArray) := ByteArray.isEmpty.certified.total xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean FloatArray.isEmpty

example (xs : FloatArray) := FloatArray.isEmpty.certified.total xs

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.isEmpty

example (s : String) :
    ObjectMeasure.Computes String.isEmpty.certified.input
      ((ObjectMeasure.inspect String.isEmpty.certified.function 0 none false).get
        (by decide +kernel)) (.text .bytes) s BinaryTest.answer s.isEmpty :=
  String.isEmpty.certified.total s

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.Meta.DiagSummary.isEmpty

example (s : Lean.Meta.DiagSummary) := Lean.Meta.DiagSummary.isEmpty.certified.total s

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Lean.FileMap.getLastLine

example (f : Lean.FileMap) :
    ObjectMeasure.Computes Lean.FileMap.getLastLine.certified.input
      ((ObjectMeasure.inspect Lean.FileMap.getLastLine.certified.function 0 (some 1) false).get
        (by decide +kernel)) .array f.positions.size
      (DirectCall.projected (Numbers.output Numbers.nat MpzGhost.ofExtent)
        (fun n => n) (fun _ _ h => h)) f.getLastLine :=
  Lean.FileMap.getLastLine.certified.total f

end CertiLean.Tactic.MeasureCallerTests
