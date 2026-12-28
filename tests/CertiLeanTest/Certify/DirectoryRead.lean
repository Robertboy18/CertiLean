/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Directory.Startup
import CertiLean.Tactic.Axioms

/-! Directory paths, retained references and the runtime's shared empty array. -/

namespace CertiLeanTest.Certify.DirectoryRead

open CertiLean.Source.Model CertiLean.Source.Model.DirectoryRead CertiLean.Runtime

/-- The erased world is present in the source call and absent from its C signature. -/
example : row.name = ``System.FilePath.readDir ∧ row.symbol = "lean_io_read_dir" ∧
    row.params = [.borrowed .text, .erased] ∧ row.dropped = [false, true] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Only the embedded-NUL error is an answer on this path, and even that
error must belong to the supplied relation. -/
theorem embedded (gives : ForeignAnswers) (x : Answer) :
    (answers gives).has row [.text "a\x00b"] x ↔
      gives.has row [.text "a\x00b"] x ∧ x = .error 12 22 "string contains NUL bytes" := by
  rw [has_iff, ForeignCall.OnPath, ite_eq_left (by rw [String.contains_char_eq]; decide)]

/-- The fresh branch cannot replace a shared empty array by a new one. -/
theorem noFreshEmpty (gives : ForeignAnswers) (path : String) (cap : Nat) :
    ¬ (answers gives).has row [.text path] (.directory cap []) := by
  rw [has_iff, success]
  exact fun h => h.2.2 rfl

/-- There is one retained reference to the argument for each file. -/
example : (Answer.directory 4 ["a", "b", "c"]).kept = [0, 0, 0] := rfl

/-- A real instance of the empty branch, returning exactly the installed
array under one newly allocated IO wrapper. -/
theorem emptyResult (s : State) (gives : ForeignAnswers) (arg world : Value)
    (path : String) (read : StringAt (CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead.installed s)
      path arg) (empty : Empty gives path) :
    let state := CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead.installed s
    let answer := state.allocate (Answer.record 0 [.heap s.next] [])
    Step s.next gives [arg, world] state answer.1 answer.2 :=
  .inr ((empty_iff ..).mpr ⟨⟨path, read, empty⟩,
    CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead.installed_root s, rfl⟩)

#assert_axioms embedded noFreshEmpty emptyResult Answer.kept_directory
#assert_axioms prefix CertiLean.Source.Model.DirectoryRead
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.DirectoryRead

open CertiLean.CompCert.V318.Concrete.Runtime in
#assert_axioms HeapHeld.makePersistent RouteWitness.validates RouteWitness.plainCheck_sound_for
  RouteWitness.check_sound_for RouteWitness.checkArms_sound_for CheckedTable.validates
  CheckedTable.node_arrayCall CheckedTable.File.Layout.presented CheckedTable.Witness.check_sound
  CheckedTable.Witness.checkArms_sound BodyFrame.increment BodyFrame.decrement BodyFrame.delete
  BodyFrame.joinBody CheckedTable.File.atGraphOn CheckedTable.File.atGraph
  CheckedTable.File.extendsFilled CheckedTable.File.afterTied CheckedTable.File.graphsAfterTied

end CertiLeanTest.Certify.DirectoryRead
