/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Source.Claim

/-!
# Clight calls with fixed arguments and entry memory

`fixedCallInputs p runtime m args` represents each input `a` by the single Clight call with the
arguments `args a`, the entry memory `m` and the caller continuation `.stop`.
`returnsCorrectly_of_fixedCalls` turns, for every `a`, a sequence of Clight steps from the call of
`fn` on these arguments to a return at `.stop` whose returned value `v` satisfies
`out.Rep ⟨args a, m, .stop⟩ (f a) v`, into
`ReturnsCorrectly (clightSystem p runtime fn).Run (fixedCallInputs p runtime m args) out f`.
This states that some run returns correctly; other runs are not constrained.
`ReturnsCorrectly.totalCorrect` turns it into `TotalCorrect` under determinism on these inputs.
-/

@[expose] public section

namespace CertiLean.Source.Claim
open CertiLean.CompCert.V318 Concrete Concrete.Laws

/-- Each source input fixes the arguments and the entry memory. The caller waits
at stop, so a return cannot be confused with an intermediate caller frame. -/
def fixedCallInputs {A : Type} (p : CheckedProgram) (runtime : Runtime.Interface)
    (m : Memory.State) (args : A → List Value) : Inputs A (ClightCall p runtime) where
  Rep a x := x = ⟨args a, m, .stop⟩
  covers _ := ⟨_, rfl⟩

/-- A family of concrete traces from the same entry memory establishes `ReturnsCorrectly`
for the Clight run of `fn`. Determinism on these inputs is the remaining hypothesis of
`ReturnsCorrectly.totalCorrect`. The result relation can handle bounded values. -/
theorem returnsCorrectly_of_fixedCalls {A B : Type} {p : CheckedProgram}
    {runtime : Runtime.Interface} {fn : Clight.Function} {m : Memory.State}
    {args : A → List Value} {out : Outputs (ClightCall p runtime) B Value} {f : A → B}
    (traces : ∀ a, ∃ v t m', ClightSemantics.Steps (clightModel p runtime)
      (Clight1FunctionEntry p runtime) (.calling (.internal fn) (args a) .stop m) t
      (.returning v .stop m') ∧ out.Rep ⟨args a, m, .stop⟩ (f a) v) :
    ReturnsCorrectly (clightSystem p runtime fn).Run (fixedCallInputs p runtime m args) out f := by
  intro a x hx
  change x = ⟨args a, m, .stop⟩ at hx
  subst x
  obtain ⟨v, _, _, steps, rep⟩ := traces a
  exact ⟨v, clightSystem_ends_of_returning_stop rfl steps, rep⟩

end CertiLean.Source.Claim
