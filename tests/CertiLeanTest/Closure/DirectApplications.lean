/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Tactic.Certify.Certify
import CertiLean.EndToEnd.Closing.Closure.ReachedSteps
import CertiLeanTest.Closure.BodyReadyTo

/-! # The direct application claim on a generated caller

When the result type is itself a function, applying the argument to one
natural can return a closure. This execution enters the generated body,
extends a closure, and returns it without calling any function.
-/

namespace CertiLeanTest.Closure.DirectApplications

open Lean CertiLean CertiLean.EndToEnd
open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC

def supply {β : Type} (f : Nat → β) (n : Nat) : β := f n

certilean supply

noncomputable abbrev program := supply.certified.input.program
noncomputable abbrev runtime := directApplicationRuntime program (dispatcher program) 0

noncomputable def code : Name → Value :=
  BodyReadyTo.sourceCode (supply.certified.input.resolved.context supply.certified.input.runtime)
    (clightModel program runtime).findSymbol (.pointer .one Offset.zero)

theorem pointers (f : Name) : ∃ b o, code f = .pointer b o := by
  unfold code BodyReadyTo.sourceCode
  split <;> exact ⟨_, _, rfl⟩

def start := (CertiLean.Runtime.State.empty.allocateClosure `f 2 []).1

def finish := (start.allocateClosure `f 2 [.tagged 11]).1.eraseObject 0

def args : List SourceValue := [.tagged 0, .heap 0, .tagged 11]

set_option maxRecDepth 65536 in
/-- All premises of the generated theorem are discharged. No callee
execution is assumed because this application supplies a proper prefix. -/
theorem run :
    ClosureReachedRun program runtime dispatcherIds code supply.certified.function
      (GeneratedValueType · supply.certified.input.declaration.type) args start finish (.heap 1) := by
  have checked := supply.certified.refines_direct (fun _ _ _ _ _ => False) 0 code
    (fun _ _ _ _ _ h => h.elim) (fun _ _ _ _ _ h => h.elim) (fun h => h.elim)
    pointers BodyReadyTo.sourceCode_pointers
  have typed : ParametersTyped supply.certified.input.declaration.params.toList args :=
    .cons (.tagged _ _ rfl) (.cons (.heap _ _ rfl) (.cons (.tagged _ _ rfl) .nil))
  exact checked.2 args start _ (.heap 1) _ typed rfl
    (.letStep (.closureApply rfl (.cons (.fvar rfl) .nil) (.inr
      ⟨0, CertiLean.Runtime.HeapObject.initialClosure `f 2 [], `f, 2, [], _, rfl, rfl, rfl, rfl,
        by decide, by decide, by decide,
        ⟨rfl, by
          change CertiLean.Runtime.allObjectValues [.tagged 11]
          simp [CertiLean.Runtime.allObjectValues, CertiLean.Runtime.Value.IsObject]⟩, rfl⟩))
      (.return rfl))

set_option maxRecDepth 65536 in
/-- A reached memory, argument correspondence and C casts for this run. -/
theorem ready :
    ∃ a m vs, ClosureEntryReached program code a start m ∧ a.ArgumentsRelation args vs ∧
      ArgumentsCasted program runtime m (supply.certified.function.parameters.map Prod.snd) vs := by
  obtain ⟨initial, init, _, a, objects, world⟩ := supply.certified.input.emptyInitialWorld
  have reached := ClosureEntryReached.initial (code := code) init world
  have zero : a.sourceNext = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro nonzero
    obtain ⟨_, h, _⟩ := world.2.2.2.2.2.2 0 nonzero
    cases h
  rw [zero] at reached
  obtain ⟨_, _, pointer⟩ := pointers `f
  obtain ⟨m, placed⟩ := reached.exists_place (arity := 2) (fixedArgs := []) (targets := [])
    (by decide) (by decide) pointer rfl (by simp) (by simp [CertiLean.Runtime.allObjectValues])
  exact ⟨a.extend, m, [.long (taggedWord 0), .pointer (a.extend.embedding 0) Offset.zero,
    .long (taggedWord 11)], placed,
    .cons ⟨.tagged 0 (by decide), trivial⟩
      (.cons (EmbeddedValueRelation.heap_iff.mpr ⟨by simp [BlockAllocation.extend, zero], rfl⟩)
        (.cons ⟨.tagged 11 (by decide), trivial⟩ .nil)),
    .cons rfl (.cons rfl (.cons rfl .nil))⟩

#assert_axioms supply.certified.refines supply.certified.refines_direct run ready

end CertiLeanTest.Closure.DirectApplications
