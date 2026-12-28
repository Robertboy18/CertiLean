/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Process.Graphs
import CertiLean.Tactic.Certify.Process.Reached
import CertiLean.Tactic.Axioms

/-! Process input modes, ownership, error aliases and nondeterministic waits. -/

namespace CertiLeanTest.Certify.Process

open CertiLean CertiLean.Runtime CertiLean.Source.Model
open CertiLean.Source.Model.Process

/-- The owner and the erased IO world are fixed by the actual source signatures. -/
example : (row .spawn).dropped = [false, true] ∧
    (row .takeStdin).dropped = [false, false, true] ∧
    (row .wait).dropped = [false, false, true] := ⟨rfl, rfl, rfl⟩

/-- The three mode bytes and both Boolean flags have their distinct bounds. -/
example : spawnShape = .node 0
    [.node 0 [] [(1, 3), (1, 3), (1, 3)], .text, .array none .text,
      .either (.nullary 0) (.node 1 [.text] []),
      .array none (.node 0 [.text, .either (.nullary 0) (.node 1 [.text] [])] [])]
    [(1, 2), (1, 2)] := rfl

/-- A launch with inherited input and piped output retains no input endpoint. -/
example (cls : Classes) : spawned cls 1 0 0 =
    .node 0 [.node 0 [.tagged 0, .external cls.file false, .external cls.file false,
      .external cls.process false] []] [] := rfl

/-- The first NUL is in the second argument. The offending object, even
when shared, is the one whose reference is retained in the error. -/
theorem embedded (cls : Classes) (x : Nested.Result) :
    Reply cls (.node 0 [.node 0 [] [1, 0, 0], .text "cmd", .array 2 [.text "a", .text "b\x00"],
      .node 1 [.text "c\x00"] [], .array 0 []] [1, 0]) x ↔
      x = ⟨[[.ctor 2, .array 1]], .error 12 22 "string contains NUL bytes"⟩ := by
  have found : firstNul (.node 0 [.node 0 [] [1, 0, 0], .text "cmd", .array 2 [.text "a", .text "b\x00"],
      .node 1 [.text "c\x00"] [], .array 0 []] [1, 0]) = some [.ctor 2, .array 1] := by
    simp [firstNul, texts, fieldsOf, String.contains_char_eq]
  rw [Reply, found]

/-- The four selected fields, including an aliased handle, are retained
in order and with multiplicity before consuming the old child. -/
example : extracted.paths = [[.ctor 0], [.ctor 1], [.ctor 2], [.ctor 3]] ∧
    extracted.output.kept = [0, 1, 2, 3] := ⟨rfl, rfl⟩

/-- Every permitted status is a possible return with the child left in
place. The argument types and world do not constrain the observed status. -/
theorem status (cls : Classes) (gives : ForeignAnswers)
    (cfg root world : Value) (s : State) (code : UInt32)
    (seen : Reads s root (.external cls.process false) .wait)
    (answer : gives.has (row .wait) [.external cls.process false] (.node 0 [.tagged code.toNat] [])) :
    let made := (Answer.node 0 [.tagged code.toNat] []).run [] s
    Step cls gives .wait [cfg, root, world] s made.1 made.2 := by
  intro made
  refine ⟨root, .external cls.process false, ⟨[], .node 0 [.tagged code.toNat] []⟩,
    ⟨cfg, world, rfl⟩, ⟨rfl, answer, .inr ⟨code, rfl⟩⟩, seen, rfl, ?_,
    [], s, s, ⟨.nil, by simp [allObjectValues]⟩, ?_, .nil _, rfl, rfl⟩
  · have small := code.toNat_lt
    change code.toNat < 2 ^ 32 at small
    exact ⟨by decide, by change 1 < RuntimeLimits.lean64.maxCtorFields; decide, by decide,
      rfl, Nat.lt_trans small (by decide), trivial⟩
  · exact fun i hi => nomatch hi

#assert_axioms embedded status
#assert_axioms prefix CertiLean.Source.Model.Nested
#assert_axioms prefix CertiLean.Source.Model.Process
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.ChildProcess
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.Nested

open CertiLean.CompCert.V318.Concrete.Runtime in
#assert_axioms BodyFrame.Scope.empty BodyFrame.Scope.ordinary BodyFrame.Scope.join
  BodyFrame.persistentIncrement BodyFrame.projection BodyFrame.decrementKnown BodyFrame.member
  CheckedTable.Witness.checkAt_sound CheckedTable.Witness.armsAt_sound
  CheckedTable.Witness.check_sound CheckedTable.Witness.checkArms_sound
  CheckedTable.Covers.insert CheckedTable.Covers.provides
  CheckedTable.File.Selection.available CheckedTable.File.SelectedBodies.ready
  CheckedTable.File.run_of_ready CheckedTable.File.run_selected

end CertiLeanTest.Certify.Process
