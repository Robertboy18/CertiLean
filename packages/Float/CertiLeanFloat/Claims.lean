/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLeanFloat.Model
public import CertiLean.Source.Claim

/-!
# Reuse an existing CertiLean claim in FloatLib

Change the result representation of any source claim, including a function assembled
from several floating-point operations. The input relation, execution, effects and
termination obligations stay fixed. Injectivity gives the reverse implication too.
-/

@[expose] public section

namespace CertiLean.IEEE

open CertiLean.Source.Claim FloatLib.Floats FloatLib.Floats.ExecFloat.Binary

variable {A B C X Y Q : Type}

/-- Record the represented result through an encoding, keeping all effects in the relation. -/
def encodeOutputs (O : Outputs X B Y) (encode : B → C) : Outputs X C Y where
  Rep x c y := ∃ b, O.Rep x b y ∧ encode b = c
  distinguishes x _ _ y := by
    rintro ⟨b, hb, rfl⟩ ⟨b', hb', rfl⟩
    exact congrArg encode (O.distinguishes x b b' y hb hb')

/-- On the image of an injective encoding, the two output conditions are equivalent. -/
theorem encode_rep_iff (O : Outputs X B Y) {encode : B → C}
    (inj : Function.Injective encode) (x : X) (b : B) (y : Y) :
    (encodeOutputs O encode).Rep x (encode b) y ↔ O.Rep x b y := by
  constructor
  · rintro ⟨b', h, e⟩
    exact inj e ▸ h
  · exact fun h => ⟨b, h, rfl⟩

variable (I : Inputs A X) (O : Outputs X B Y) (f : A → B)

/-- An injective output conversion preserves and reflects all terminating runs. -/
theorem encode_partial_iff (run : X → Y → Prop) {encode : B → C}
    (inj : Function.Injective encode) :
    PartialCorrect run I (encodeOutputs O encode) (encode ∘ f) ↔ PartialCorrect run I O f := by
  simp only [PartialCorrect, Function.comp_apply, encode_rep_iff O inj]

/-- Existence of a run returning the specified result is also preserved both ways. -/
theorem encode_returns_iff (run : X → Y → Prop) {encode : B → C}
    (inj : Function.Injective encode) :
    ReturnsCorrectly run I (encodeOutputs O encode) (encode ∘ f) ↔ ReturnsCorrectly run I O f := by
  simp only [ReturnsCorrectly, Function.comp_apply, encode_rep_iff O inj]

/-- Encoding changes only the result of the specification. Must-termination is identical. -/
theorem encode_total_iff (S : StepSystem X Q Y) {encode : B → C}
    (inj : Function.Injective encode) :
    TotalCorrect S I (encodeOutputs O encode) (encode ∘ f) ↔ TotalCorrect S I O f :=
  and_congr_left' (encode_partial_iff I O f S.Run inj)

native_width_pair in
binary_namespace ConfiguredBinary {
  /-- Any function with a native floating-point result has the equivalent FloatLib claim.
  FloatLib's arithmetic laws can then rewrite the imported result under the lambda. -/
  theorem total_iff (S : StepSystem X Q Y) (input : Inputs A X)
      (output : Outputs X NativeFloat Y) (spec : A → NativeFloat) :
      TotalCorrect S input (encodeOutputs output (fun z => (ofNativeFloat z : ConfiguredBinary)))
        (fun a => ofNativeFloat (spec a)) ↔ TotalCorrect S input output spec :=
    encode_total_iff input output spec S ofNativeFloat_injective
}

end CertiLean.IEEE
