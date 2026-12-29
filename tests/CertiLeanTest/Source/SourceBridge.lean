/- Released under Apache 2.0 license as described in the file LICENSE. -/

module

public import CertiLean.Source.Claim.Contract
import CertiLean.Tactic.Axioms
public import CertiLeanTest.Source.ReturnOrLoop

/-!
# Checking contract proofs against divergence and wrong replacements

The same contract works for an opaque value on two systems. Only one
terminates. A replacement for the identity works on a restricted domain.
-/

public section

namespace CertiLeanTest.Source.SourceBridge

open CertiLean.Source.Claim
open CertiLean.Source.Claim.Contract
open CertiLeanTest.Source.ReturnOrLoop

/-- The interface exposes a law, even though the body is opaque. -/
opaque answer : {n : Nat // n = 0} := ⟨0, rfl⟩

/-- Each completed run witnesses the zero contract, even with the loop edge. -/
private theorem runsZero : Respects returnOrLoop inputs outputs (fun _ => True)
    (fun _ n => n = 0) := by
  intro a _ x hx y run
  exact ⟨0, returnOrLoop_partialCorrect a x hx y run, rfl⟩

/-- The source law gives a result on every terminating path. -/
theorem partialExample :
    PartialCorrect returnOrLoop.Run (onDomain inputs (fun _ => True)) outputs
      (fun _ => answer.val) :=
  partialOn (f := fun _ => answer.val) runsZero
    (fun _ _ _ _ hb hc => hb.trans hc.symm) (fun _ _ => answer.property)

/-- The same result on the same runs cannot rule out the loop. -/
theorem loopRejected :
    ¬ TotalCorrect returnOrLoop (onDomain inputs (fun _ => True)) outputs
      (fun _ => answer.val) := by
  intro total
  have needed := (totalOn_iff (f := fun _ => answer.val) runsZero
    (fun _ _ _ _ hb hc => hb.trans hc.symm)).mp total
  exact returnOrLoop_not_halts (needed.1 ⟨(), trivial⟩ () trivial)

/-- With the loop edge removed, a one-step rank suffices for totality. -/
theorem opaqueTotal :
    TotalCorrect returnOnly (onDomain inputs (fun _ => True)) outputs
      (fun _ => answer.val) := by
  have runs : Respects returnOnly inputs outputs (fun _ => True) (fun _ n => n = 0) :=
    fun a _ x hx y run => ⟨0, returnOnly_totalCorrect.1 a x hx y run, rfl⟩
  refine (totalOn_iff (f := fun _ => answer.val) runs
    (fun _ _ _ _ hb hc => hb.trans hc.symm)).mpr ⟨?_, fun _ _ => answer.property⟩
  let rank : State → Nat
    | .start => 1
    | .done => 0
  refine terminatesOfDecrease (fun _ _ _ => True) (fun _ _ t q => rank t < rank q)
    (fun _ _ _ => (measure rank).wf) (fun _ _ _ => trivial) ?_
  intro a x _ q _
  cases q with
  | done => exact .inl ⟨0, rfl, rfl⟩
  | start =>
    refine .inr ⟨⟨.done, rfl, rfl⟩, ?_⟩
    intro t step
    have eq : t = .done := step.2
    subst t
    exact ⟨trivial, Nat.zero_lt_one⟩

/-- Reuse a checked implementation on just the zero input. -/
@[expose] def naturals : Inputs Nat Unit where
  Rep _ _ := True
  covers _ := ⟨(), trivial⟩

/-- On input zero the one-step machine computes the constant zero. -/
private theorem zeroOnly :
    TotalCorrect returnOnly (onDomain naturals (fun n => n = 0)) outputs (fun _ => 0) :=
  ⟨fun _ => returnOnly_totalCorrect.1 (), fun _ => returnOnly_totalCorrect.2 ()⟩

/-- The zero contract suffices for identity on this restricted domain. -/
theorem restricted :
    TotalCorrect returnOnly (onDomain naturals (fun n => n = 0)) outputs
      (fun n => n.val) :=
  (replacement_iff (f := id) (impl := fun _ => 0) zeroOnly).mpr (fun _ h => h)

/-- A proof for a different public result cannot pass the equality check. -/
theorem wrongResultRejected :
    ¬ TotalCorrect returnOnly (onDomain naturals (fun n => n = 0)) outputs
      (fun _ => 1) := by
  intro h
  have eq := (replacement_iff (f := fun _ => 1) (impl := fun _ => 0) zeroOnly).mp h
  exact Nat.one_ne_zero (eq 0 rfl)

/-- Extending the same identity claim to all naturals fails at one. -/
theorem wideningRejected :
    ¬ TotalCorrect returnOnly naturals outputs id := by
  intro h
  obtain ⟨y, run, value⟩ := h.returnsCorrectly 1 () trivial
  exact Nat.one_ne_zero
    (outputs.distinguishes () _ _ y value (returnOnly_totalCorrect.1 () () trivial y run))

#assert_axioms partialOn totalOn_iff replacement_iff terminatesOfDecrease
#assert_axioms partialExample opaqueTotal loopRejected restricted wrongResultRejected wideningRejected

end CertiLeanTest.Source.SourceBridge
