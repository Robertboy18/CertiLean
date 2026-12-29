/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import Init.Data.ByteArray.Basic
import Init.Data.String.Iterator
import Std.Http.Protocol.H1.Reader

/-!
# Operations on a collection and a position in the same constructor

The LP64 bound constrains only the measured collection. The position can
be beyond the end or a heap number too large to fit in a tagged word.
The nested reader also has a leading argument that is ignored at runtime.
-/

namespace CertiLean.Tactic.MeasuredFieldsTests

open CompCert.V318 Concrete Concrete.Runtime EmitC
open ObjectMeasure
open CertiLean.Runtime.Header.Inline

private theorem emptyFits : Kind.Fits .bytes .empty := by
  unfold Kind.Fits
  decide +kernel

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ByteArray.Iterator.atEnd

example (it : ByteArray.Iterator) (fits : Kind.Fits .bytes it.array) :=
  ByteArray.Iterator.atEnd.certified.total it fits

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean ByteArray.Iterator.hasNext

example (n : Nat) := ByteArray.Iterator.hasNext.certified.total ⟨.empty, n⟩ emptyFits

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean String.Legacy.Iterator.remainingBytes

example (s : String) (fits : Kind.Fits (.text .bytes) s) :=
  String.Legacy.Iterator.remainingBytes.certified.total ⟨s, ⟨2 ^ 130⟩⟩ fits

/-- info: #assert_axioms: checked 2, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs (drop warning, all) in
certilean Std.Http.Protocol.H1.Reader.remainingBytes

example (r : Std.Http.Protocol.H1.Reader dir) (fits : Kind.Fits .bytes r.input.array) :=
  Std.Http.Protocol.H1.Reader.remainingBytes.certified.total r fits

-- A shared slot cannot simultaneously hold a pointer and a tagged position.
example (m : Memory.State) (parent obj : Block) (s : NaturalOperands.Slot)
    (path : Link (some s) m parent obj) (n : Nat) :
    ¬ NumericField.Holds .natural m parent s.field (.long (taggedWord n)) n := by
  intro h
  have eq := Option.some.inj (path.2.symm.trans h.load)
  cases eq

-- Coverage includes an empty collection paired with an arbitrary MPZ position.
example (p : CheckedProgram) (rt : Interface) (l : Fields.Layout) (n : Nat) :
    ∃ x, (Fields.inputs p rt l .bytes .empty n emptyFits).Rep () x :=
  (Fields.inputs p rt l .bytes .empty n emptyFits).covers ()

end CertiLean.Tactic.MeasuredFieldsTests
