/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CertiLean.Tactic.Certify.Fresh.Answers
import CertiLean.Tactic.Axioms

/-! # Missing keys and fresh lookup results -/

namespace CertiLeanTest.Certify.FreshAnswers

open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.Source.Model
open CertiLean.Runtime

/-- A missing key returns none directly at every memory. -/
theorem absent (ghost : MpzGhost) (m : CertiLean.CompCert.V318.Concrete.Memory.State)
    {key : CertiLean.CompCert.V318.Concrete.Value} {text : String}
    (held : CertiLean.Source.Claim.stringObjectRep.holds m text key) :
    (Contract.answerEntry .getenv).rule ghost [key] m (.long (taggedWord 0)) m :=
  ⟨key, .tagged 0, m, m, text, ⟨rfl, held⟩, Or.inl rfl,
    by unfold FreshAnswer.Fits; decide, rfl, rfl, .tagged⟩

/-- The clock contract admits the epoch even with no initial heap. -/
theorem epochCall (ghost : MpzGhost) (m : CertiLean.CompCert.V318.Concrete.Memory.State) :
    ∃ v out, (Contract.answerEntry .now).rule ghost [] m v out :=
  ⟨_, _, .long (taggedWord 0), .clock 0 0, m, m, "", ⟨rfl, rfl⟩, ⟨0, rfl⟩,
    by simp [FreshAnswer.clock, FreshAnswer.Fits]; decide, rfl, rfl,
    .unary (.binary (.small (by unfold IntSmall; decide)) (.small (by unfold IntSmall; decide)))⟩

/-- The file size and link count precede the kind byte. -/
example : FreshAnswer.metadata ⟨0, 2⟩ ⟨1, 3⟩ 258 4 1 =
    .unary 0 (.binary 0 (.unary 0 (.integer 0) [2,0,0,0]) (.unary 0 (.integer 1) [3,0,0,0])
      [2,1,0,0,0,0,0,0,4,0,0,0,0,0,0,0,1]) := rfl

example : (FreshAnswer.error 11 2 "").retains = true := rfl
example : (FreshAnswer.error 12 22 "").retains = true := rfl
example : (FreshAnswer.error 5 5 "").retains = false := rfl

example : AnswerOp.validKey "" = false ∧ AnswerOp.validKey "a=b" = false ∧
    AnswerOp.validKey "a\x00b" = false ∧ AnswerOp.validKey "a" = true := by
  simp only [AnswerOp.validKey, String.contains_char_eq]
  decide

example : ¬ AnswerOp.Allowed .getenv "a=b" (.environment (some "")) := by
  simp [AnswerOp.Allowed, FreshAnswer.environment, AnswerOp.validKey, String.contains_char_eq]
  <;> decide

example (x : FreshAnswer) : AnswerOp.Allowed .realpath "a\x00b" x ↔
    x = .error 12 22 "string contains NUL bytes" := by
  simp [AnswerOp.Allowed, show "a\x00b".contains '\x00' = true by rw [String.contains_char_eq]; decide]

example (x : FreshAnswer) : AnswerOp.Allowed .metadata "a\x00b" x ↔
    x = .error 12 22 "string contains NUL bytes" := by
  simp [AnswerOp.Allowed, show "a\x00b".contains '\x00' = true by rw [String.contains_char_eq]; decide]

example : AnswerOp.metadataTag 2 = 11 ∧ AnswerOp.metadataTag 5 = 5 ∧
    AnswerOp.metadataTag 22 = 12 ∧ AnswerOp.metadataTag 14 = 1 := by decide

/-- A clock answer at the epoch fits the representation. -/
theorem epoch (s : State) (world : Value) :
    AnswerOp.Step .now [world] s ((FreshAnswer.clock 0 0).run (.tagged 0) s).1 (.heap (s.next + 1)) :=
  ⟨.tagged 0, .clock 0 0, s, s, "", ⟨⟨world, rfl⟩, rfl⟩, ⟨0, rfl⟩,
    by simp [FreshAnswer.clock, FreshAnswer.Fits]; decide, rfl, rfl, rfl⟩

#assert_axioms absent epoch epochCall
#assert_axioms prefix CertiLean.Source.Model.AnswerOp
#assert_axioms prefix CertiLean.Source.Model.FreshAnswer
#assert_axioms prefix CertiLean.CompCert.V318.Concrete.Runtime.FreshAnswers

end CertiLeanTest.Certify.FreshAnswers
