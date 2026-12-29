module
import all Lake.Build.Trace
import Std.WP
import Lean.Elab.Tactic.VCGen
import CertiLean.Tactic.Axioms

/-!
# Effectful dependency collection

A client specifies what each lookup returns and which invariant it preserves.
Lake's effectful collection then agrees with a pure left fold on the same
inputs, including duplicates. The proof places no bound on the list length.
-/

namespace CertiLean.Toolchain
open Lake Std.WP

set_option experimental.vcgen true

variable {A T : Type} [MixTrace T] {σ : Type}
  [ComputeTrace A (StateM σ) T]

/-- A successful lookup supplies the trace for this input and restores the
invariant needed by the next lookup. The accumulator may already be nonempty. -/
private theorem accumulate (value : A → T) (P : σ → Prop)
    (read : ∀ a : A, ⦃P⦄ (computeTrace a : StateM σ T) ⦃fun x s => x = value a ∧ P s⦄)
    (xs : List A) (seed : T) :
    ⦃P⦄ xs.foldlM (m := StateM σ) (fun s a => do pure (mixTrace s (← computeTrace a))) seed
    ⦃fun x s => x = (xs.map value).foldl mixTrace seed ∧ P s⦄ := by
  induction xs generalizing seed with
  | nil => simp; vcgen <;> grind
  | cons a xs ih =>
    simp only [List.foldlM_cons, List.map_cons, List.foldl_cons]
    vcgen [read, ih] <;> grind

/-- Lake's collected trace agrees with the pure trace and preserves the
lookup invariant. The same specification works for any trace representation. -/
theorem computeList_spec [NilTrace T] (value : A → T) (P : σ → Prop)
    (read : ∀ a : A, ⦃P⦄ (computeTrace a : StateM σ T) ⦃fun x s => x = value a ∧ P s⦄)
    (xs : List A) :
    ⦃P⦄ (computeListTrace xs : StateM σ T) ⦃fun x s => x = mixTraceList (xs.map value) ∧ P s⦄ :=
  accumulate value P read xs nilTrace

#assert_axioms computeList_spec
end CertiLean.Toolchain
