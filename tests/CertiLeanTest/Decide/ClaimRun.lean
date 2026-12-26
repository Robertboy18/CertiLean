/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Decide

/-!
# What one run says about a function with a correctness claim

Two consequences of the theorems in `CertiLean.Source.Decide`:
* a run that returns `true` gives `r a = true`: `PartialCorrect.eq_of_run` at `true`;
* the existence of such a run proves the proposition: `TotalCorrect.of_run_true`.
-/

namespace CertiLean.Source.Claim

variable {A X Q Y : Type}

example {Run : X → Y → Prop} {I : Inputs A X} {O : Outputs X Bool Y} {r : A → Bool}
    (h : PartialCorrect Run I O r) {a : A} {x : X} {y : Y} (hx : I.Rep a x) (hrun : Run x y)
    (hy : O.Rep x true y) : r a = true :=
  h.eq_of_run hx hrun hy

example {S : StepSystem X Q Y} {I : Inputs A X} {O : Outputs X Bool Y} {r : A → Bool} {p : Prop}
    [Decidable p] (h : TotalCorrect S I O r) {a : A} (hr : r a = decide p)
    (htrue : ∃ x y, I.Rep a x ∧ S.Run x y ∧ O.Rep x true y) : p :=
  let ⟨_, _, hx, hrun, hy⟩ := htrue
  h.of_run_true hr hx hrun hy

end CertiLean.Source.Claim
