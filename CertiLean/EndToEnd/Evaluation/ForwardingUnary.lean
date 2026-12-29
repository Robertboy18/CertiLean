/- Released under the Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.EndToEnd.Evaluation.ForwardingTest

/-!
# Borrowed predicates after arity reduction

The wrapper may drop any unused parameters. The worker receives exactly
the word at the compiler-selected position and returns the source byte.
-/

@[expose] public section

namespace CertiLean.EmitC.ForwardingTest

open CompCert.V318 Concrete Concrete.Runtime ClightSemantics
open Tactic.Header.Inline.ObjectBody (object)
open Tactic.Header.Inline
open GeneratedMain EndToEnd Source.Claim RuntimeRefinement DirectCall

/-- A realizable argument relation that survives entry to either frame. -/
structure Borrowed where
  holds : Memory.State → Value → Prop
  covers : ∃ m v, holds m v
  cast : ∀ {m v}, holds m v → Scalar.CanonicalFor object v
  preserved : ∀ {m t v}, holds m v → m.PreservesExistingBlocks t → holds t v

/-- Exactly one selected word is required. The remaining arguments may
even point to the very same object. -/
def Borrowed.inputs (r : Borrowed) (s : Slots 1) (p : CheckedProgram) (rt : Interface) :
    Inputs Unit (ClightCall p rt) :=
  s.inputs p rt (fun m vs => ∃ v, vs = [v] ∧ r.holds m v) (by
    obtain ⟨m, v, h⟩ := r.covers
    exact ⟨m, [v], rfl, v, rfl, h⟩)

/-- Return the source answer at all calls with a represented argument. -/
def Computes (i : Closing.Input) (s : Slots 1) (r : Borrowed) (result : Bool) : Prop :=
  let rt := chosenBase i.program MpzGhost.ofExtent
  TotalCorrect (clightMemorySystem i.program rt i.function)
    ((r.inputs s i.program rt).atCalls fun _ _ h => h)
    (BinaryTest.answer.outputs i.program rt) (fun _ => result)

/-- Supply the worker with the represented word in the extended memory
of the caller. The wrapper still checks the actual compiler argument. -/
theorem unary {i j : Closing.Input} {l : DirectCall.Layout} {s : Slots 1} {fs}
    (ok : Checked i j l s fs) (r : Borrowed) (result : Bool)
    (inside : ∀ {m v}, r.holds m v → Run j [v] m result) : Computes i s r result := by
  let rt := chosenBase i.program MpzGhost.ofExtent
  refine DirectCall.total ok.member ok.closed (r.inputs s i.program rt)
    (fun _ _ h => h) BinaryTest.answer result ?_
  rintro call ⟨_, select, v, rfl, holds⟩
  refine returns ok select ?_ (fun _ h => inside (r.preserved holds h))
  intro w member
  obtain rfl := List.mem_singleton.mp member
  exact r.cast holds

end CertiLean.EmitC.ForwardingTest
