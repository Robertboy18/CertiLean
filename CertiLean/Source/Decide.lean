/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Source.Claim

/-!
# Soundness of `certified_decide`

`certified_decide` (`Tactic.Decide`) proves a closed decidable proposition `p` from the compiled
code of a decision procedure. The decision procedure is a root `r : A → Bool` with `r a = decide p`
at one input `a`: the decision function of `p` with its integer literals as parameters, or the
constant `root : Bool := decide p`, whose total correctness claim `root.certified.total` from `certify` is
about `fun (_ : Unit) => root`, a function on the input tuple `Unit` of a declaration without
parameters.

The theorems here are stated for an arbitrary transition system `S`, input representation `I` and
output representation `O` (`Claim.StepSystem`, `Claim.Inputs`, `Claim.Outputs`); `certify` states
them with `Claim.clightSystem`, `Claim.clightCallInputs` and `Claim.clightOutputs` (the Clight
steps of a call of the root's function in `Concrete.clightModel`, the encoded arguments, and the
Clight value of the returned Boolean).

* `PartialCorrect.eq_true_of_run`: partial correctness for `r` and one run from a represented input of `a`
  that ends in an outcome representing `true` give `r a = true`.
* `TotalCorrect.of_run_true`: total correctness for `r`, `r a = decide p` and such an observed run give
  `p`. The observation is the one premise that is not a claim about all executions.
* `TotalCorrect.of_exists_run_true`: the same with the run, its input and its outcome under one
  existential. That premise is what a per-use axiom for a native run would state; nothing assumes
  it.
* `TotalCorrect.decide_eq` gives the exact Boolean, including a false result, by uniqueness
  of the function computed under the same input and output representations.
* `TotalCorrect.of_totalCorrect_at`: total correctness for `r`, `r a = decide p` and total correctness of the
  same system for the constant function `true` at one represented start of `a` give `p`. This is
  the form of the default mode of `certified_decide`: `r` is the decision function with the
  literals of `p` as parameters, and the second claim is a checked replay of its Clight call on
  those literals (`EndToEnd.Replay.of_checkRounds`).
* `TotalCorrect.of_totalCorrect_true`: the same over the inputs of `r` itself. This is the form of
  the kernel route of `certified_decide`: the kernel checks the second claim by evaluating the
  denotation of the recorded impure LCNF body of the root (the code that EmitC prints) against
  `true`, and the refinement of `certify` carries that evaluation to the Clight program.

Only partial correctness and the coverage and termination parts of total correctness are used: the
observed run fixes one outcome, and `Outputs.distinguishes` makes that outcome decide `r a`.
-/

namespace CertiLean.Source.Claim

variable {A X Q Y : Type}

/-- Partial correctness for a Boolean function `r` and one run of `Run` from a represented input `x` of `a`
that ends in an outcome `y` representing `true` give `r a = true`. -/
theorem PartialCorrect.eq_true_of_run {Run : X → Y → Prop} {I : Inputs A X}
    {O : Outputs X Bool Y} {r : A → Bool} (h : PartialCorrect Run I O r) {a : A} {x : X} {y : Y}
    (hx : I.Rep a x) (hrun : Run x y) (hy : O.Rep x true y) : r a = true :=
  O.distinguishes x _ _ y (h a x hx y hrun) hy

/-- **Exact decision semantics.** For any input and any of its representations,
a Boolean answer is Lean's decision exactly when some execution returns it.
This covers both truth values. Termination supplies the forward direction,
and the output representation excludes any contrary answer, even when the
machine has multiple possible executions. This assumes a total correctness certificate
for the decision procedure, not that certificate search always succeeds. -/
theorem TotalCorrect.decide_iff_run {S : StepSystem X Q Y} {I : Inputs A X}
    {O : Outputs X Bool Y} {r : A → Bool} {p : Prop} [Decidable p]
    (h : TotalCorrect S I O r) {a : A} (hr : r a = decide p)
    {x : X} (hx : I.Rep a x) (b : Bool) :
    decide p = b ↔ ∃ y, S.Run x y ∧ O.Rep x b y := by
  rw [← hr]
  constructor
  · rintro rfl
    exact h.returnsCorrectly a x hx
  · rintro ⟨y, run, out⟩
    exact O.distinguishes x _ _ y (h.partialCorrect a x hx y run) out

/-- **Soundness of an observed run.** Total correctness for a Boolean function `r` over the transition
system `S`, `r a = decide p`, and one execution of `S` from a represented input `x` of `a` that ends
(`StepSystem.Run`) in an outcome `y` representing `true` prove `p`. -/
theorem TotalCorrect.of_run_true {S : StepSystem X Q Y} {I : Inputs A X} {O : Outputs X Bool Y}
    {r : A → Bool} {p : Prop} [Decidable p] (h : TotalCorrect S I O r) {a : A}
    (hr : r a = decide p) {x : X} {y : Y} (hx : I.Rep a x) (hrun : S.Run x y)
    (hy : O.Rep x true y) : p :=
  of_decide_eq_true ((h.decide_iff_run hr hx true).mpr ⟨y, hrun, hy⟩)

/-- A certified observation agrees with Lean's decision for any decidable proposition.
Both certificates must refer to the same system and representations. -/
theorem TotalCorrect.decide_eq {S : StepSystem X Q Y} {I : Inputs A X} {O : Outputs X Bool Y}
    {r : A → Bool} {p : Prop} [Decidable p] (h : TotalCorrect S I O r)
    {a : A} (hr : r a = decide p) {b : Bool} (observed : TotalCorrect S I O fun _ => b) :
    decide p = b :=
  hr.symm.trans (congrFun (h.unique observed) a)

/-- **Soundness of a checked run.** Total correctness for `r`, `r a = decide p`, and total correctness of the
same system for the constant `true` over other inputs `J`, at a start `x` that represents `a`
under `I` and some `c` under `J`, prove `p`. `J` can fix more of the start than `I`, such as the
entry memory of a checked replay; the second claim then covers that one start only. -/
theorem TotalCorrect.of_totalCorrect_at {C : Type} {S : StepSystem X Q Y} {I : Inputs A X}
    {J : Inputs C X} {O : Outputs X Bool Y} {r : A → Bool} {p : Prop} [Decidable p]
    (h : TotalCorrect S I O r) {a : A} (hr : r a = decide p) {c : C}
    (htrue : TotalCorrect S J O fun _ => true) {x : X} (hx : I.Rep a x) (hc : J.Rep c x) : p :=
  let ⟨_, hrun⟩ := (htrue.2 c x hc).ends
  h.of_run_true hr hx hrun (htrue.1 c x hc _ hrun)

/-- A certified observation of true over the same inputs proves the proposition. -/
theorem TotalCorrect.of_totalCorrect_true {S : StepSystem X Q Y} {I : Inputs A X}
    {O : Outputs X Bool Y} {r : A → Bool} {p : Prop} [Decidable p] (h : TotalCorrect S I O r)
    {a : A} (hr : r a = decide p) (htrue : TotalCorrect S I O fun _ => true) : p :=
  of_decide_eq_true (h.decide_eq hr htrue)

/-- **Soundness of an observed run, packed.** Total correctness for a Boolean function `r` over the
transition system `S`, `r a = decide p`, and some execution of `S` from a represented input of `a`
that ends in an outcome representing `true` prove `p`. The input and the execution are existential
because a run of a binary does not determine them; a per-use axiom for a native run of
`certified_decide` would state this premise, and nothing in the repository assumes it. -/
theorem TotalCorrect.of_exists_run_true {S : StepSystem X Q Y} {I : Inputs A X}
    {O : Outputs X Bool Y} {r : A → Bool} {p : Prop} [Decidable p] (h : TotalCorrect S I O r)
    {a : A} (hr : r a = decide p) (hrun : ∃ x y, I.Rep a x ∧ S.Run x y ∧ O.Rep x true y) : p :=
  let ⟨_, _, hx, hrun, hy⟩ := hrun
  h.of_run_true hr hx hrun hy

end CertiLean.Source.Claim
