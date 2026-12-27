/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.Claim

/-!
# Transfer properties of Lean functions to compiled programs

A total correctness certificate lets us use any property of a Lean function,
including properties that relate its output to its input. Execution and
termination are measured in the original transition system and representation.
-/

@[expose] public section

namespace CertiLean.Source.Claim

variable {A B X Y Q : Type}

/-- Every execution on a represented input terminates, and every outcome represents
a value satisfying the given postcondition for that input. -/
def Ensures (S : StepSystem X Q Y) (I : Inputs A X) (O : Outputs X B Y)
    (post : A → B → Prop) : Prop :=
  Terminates S I ∧ ∀ a x, I.Rep a x → ∀ y, S.Run x y → ∃ b, O.Rep x b y ∧ post a b

variable {S : StepSystem X Q Y} {I : Inputs A X} {O : Outputs X B Y}
  {f : A → B} {post : A → B → Prop}

/-- Carry an input-output property across a compiler certificate, keeping its
universal termination guarantee. -/
theorem TotalCorrect.ensures (h : TotalCorrect S I O f) (spec : ∀ a, post a (f a)) :
    Ensures S I O post :=
  ⟨h.terminates, fun a x hx y run => ⟨f a, h.partialCorrect a x hx y run, spec a⟩⟩

/-- A property holds for the compiled program exactly when it holds for the
source. The reverse direction uses input coverage and uniqueness of decoding,
so it cannot succeed by excluding executions. -/
theorem TotalCorrect.ensures_iff (h : TotalCorrect S I O f) :
    Ensures S I O post ↔ ∀ a, post a (f a) := by
  refine ⟨?_, h.ensures⟩
  intro ok a
  obtain ⟨x, input⟩ := I.covers a
  obtain ⟨y, run, value⟩ := h.returnsCorrectly a x input
  obtain ⟨b, output, holds⟩ := ok.2 a x input y run
  exact O.distinguishes _ _ _ _ output value ▸ holds

end CertiLean.Source.Claim
