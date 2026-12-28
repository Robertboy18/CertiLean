/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

import CertiLean.Tactic.Certify.Publication.Entry
import CertiLean.Tactic.Certify.Publication.OrderedReader
import CertiLean.Tactic.Certify.Publication.Guards
import CertiLean.Tactic.Axioms

open Lean CertiLean.EndToEnd CertiLean.EndToEnd.IOPublication
open CertiLean.Source.Model

namespace CertiLeanTest.Certify.SuppliedReader

/-- Select the actual byte operation, without depending on the order of the table. -/
private abbrev op : ForeignOp :=
  atIndex (foreignCalls.findIdx (·.name == ``IO.getRandomBytes)) rfl

/-- Check the real operation's signature, answers and concurrency flag. -/
private theorem row : ByteRow op :=
  ⟨rfl, rfl, rfl, rfl, fun _ => trivial⟩

/-- The request can return eight bytes in a larger backing store. -/
theorem success (gives : ForeignAnswers) (a b c d e f g h : UInt8)
    (yes : gives.has op.1 [.scalar (.usize 8)] (bytes 16 [a,b,c,d,e,f,g,h])) :
    Reply op 8 (bytes 16 [a,b,c,d,e,f,g,h]) gives :=
  row.success (by decide : 8 ≤ 16) (by decide) yes

/-- IO errors remain possible on that exact same request. -/
theorem error (gives : ForeignAnswers) (e : Answer) (typed : Shape.ioError.Has [] e)
    (fits : (Answer.node 1 [e] []).Fits)
    (yes : gives.has op.1 [.scalar (.usize 8)] (.node 1 [e] [])) :
    Reply op 8 (.node 1 [e] []) gives :=
  (row.error typed fits yes).2

/-- The most significant bit is retained and reaches the conversion boundary. -/
theorem high : (decoded 0 0 0 0 0 0 0 128).toNat = 2^63 := rfl

/-- In particular no checked initializer can run with an empty answer relation. -/
theorem unanswered (file : Supplier) (key : Name × String) (checked : file.Checked key)
    (value s result) :
    ¬ CertiLean.Exec (CertiLean.Runtime.model (file.primitives .none value))
      .empty s file.input.code result := by
  intro ran
  -- Even the reader-independent initializer needs a permitted IO reply.
  have started := checked.initializes.2 (fun _ _ => True) (by
    unfold Supplier.Accepts
    intros
    trivial)
  obtain ⟨_, impossible, _⟩ := started.2.2.1 .none value s result ran
  exact impossible

#assert_axioms success error high unanswered
#assert_axioms Supplier.Checked.initializes Supplier.fromFrontier Supplier.Checked.reader Supplier.Checked.ordered
#assert_axioms CertiLean.Tactic.Certify.Publication.reflected

end CertiLeanTest.Certify.SuppliedReader
