/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Simulation.Concrete.Closure.UnderApplication
import CertiLean.Tactic.Axioms

/-! # Two applications of a closure with a captured argument

The first application transfers the captured value 7 and supplies 11.
The second application supplies 13, so the callee receives all three values.
-/

namespace CertiLeanTest.Closure.UnderApplication

open Lean CertiLean.Runtime

def start := (State.empty.allocateClosure `test 3 [.tagged 7]).1

def partialState := (start.allocateClosure `test 3 [.tagged 7, .tagged 11]).1.eraseObject 0

theorem first : exclusiveUnderApply (.heap 0) [.tagged 11] start partialState (.heap 1) :=
  ⟨0, HeapObject.initialClosure `test 3 [.tagged 7], `test, 3, [.tagged 7], _, rfl, rfl,
    rfl, rfl, by decide, by decide, by decide,
    ⟨rfl, by simp [allObjectValues, Value.IsObject]⟩, rfl⟩

theorem below : start.HeapBelowNext :=
  State.empty.allocate_heapBelowNext _ (fun _ _ h => nomatch h)

theorem saved : partialState.heap 1 =
    some (HeapObject.initialClosure `test 3 [.tagged 7, .tagged 11]) :=
  (first.result below (old := HeapObject.initialClosure `test 3 [.tagged 7]) rfl rfl).2.2

/-- A callee observes both argument groups in order, with both closures gone. -/
def probe (name : Name) (args : List Value) (s t : State) (v : Value) : Prop :=
  name = `test ∧ args = [.tagged 7, .tagged 11, .tagged 13] ∧
    s.heap 0 = none ∧ s.heap 1 = none ∧ t = s ∧ v = .tagged 13

theorem second : exclusiveApplyClosure probe (.heap 1) [.tagged 13]
    partialState (partialState.eraseObject 1) (.tagged 13) :=
  first.finish below (old := HeapObject.initialClosure `test 3 [.tagged 7]) rfl rfl rfl
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Neither a short nor an excessive application can use the old saturating rule. -/
theorem rejectsOtherLengths {call args t v} (ne : args.length ≠ 2) :
    ¬ saturatingApplyClosure call (.heap 0) args start t v := by
  intro h
  have n := (h.arity (old := HeapObject.initialClosure `test 3 [.tagged 7]) rfl rfl).1
  simp only [List.length_singleton] at n
  omega

#assert_axioms first saved second rejectsOtherLengths

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC
open ClosureApplicationRuntimeLayer

private def code (_ : Name) : Concrete.Value := .pointer .one Offset.zero

private def initial := (Memory.empty.allocate 0 8).1

private def world : BlockAllocation where
  sourceNext := 0
  targetNext := initial.nextBlock
  embedding := ⟨fun _ => .one, (fun h => nomatch h), (fun h => nomatch h)⟩
  digits := DigitTable.witness

private theorem related (ids : ProjectionHeaderClight.Identifiers) :
    AllocationStateRelation ids (fun _ => False) world CertiLean.Runtime.State.empty initial where
  sourceNext_eq := rfl
  targetNext_eq := rfl
  sourceWellFormed := ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  avoidsReserved := fun _ _ h => h
  constructors := fun _ _ _ _ _ h => nomatch h

/-- Construct the initial memory, execute the first call and read the
callee and its three arguments from the new block in the second call. -/
theorem firstCall (ids : ProjectionHeaderClight.Identifiers) :
    ∃ m w done,
      (withPrefixes Interface.empty).externalCall
        (applyExternal LP64ClightContext.context applyOneArity)
        [.pointer initial.nextBlock Offset.zero, .long (taggedWord 11)] m
        Interface.empty.emptyTrace w done ∧
      ApplyExclusiveCall done w [.long (taggedWord 13)] (code `test)
        [.long (taggedWord 7), .long (taggedWord 11), .long (taggedWord 13)] 2 ∧
      ∃ released, ApplyOneExclusiveRelease w done released := by
  obtain ⟨_, m, _, _, _, rel, counts, closures, old⟩ :=
    allocateCountedClosure (n := 3) (code := code) (f := `test) (saved := [.tagged 7])
      (targets := [.long (taggedWord 7)]) rfl (related ids)
      (fun _ _ h => nomatch h) (fun _ _ _ _ _ h => nomatch h) (fun _ h => nomatch h)
      (.cons ⟨.tagged 7 (by decide), trivial⟩ .nil) (by decide)
      (by simp [allObjectValues, CertiLean.Runtime.Value.IsObject])
  have checked := countedUnderApplications (base := Interface.empty) (ids := ids)
    (code := code) (fun _ => ⟨_, _, rfl⟩)
  obtain ⟨w, done, later, step, _, _, post, _, endClosures, _, value⟩ :=
    (checked _ _ _ _ _ first).2 applyOneArity rfl _ _ _ _ [.long (taggedWord 11)]
      rel counts closures (fun _ h => nomatch h) (fun _ h => nomatch h)
      (.cons old (.cons ⟨.tagged 11 (by decide), trivial⟩ .nil))
  obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp value
  have block := endClosures 1 _ `test 3 [.tagged 7, .tagged 11] saved rfl
  obtain ⟨targets, applyCall, len, read⟩ :=
    ClosureBlockRelation.exists_applyExclusiveCall (fixedArgs := [.tagged 7, .tagged 11])
      (header := (HeapObject.initialClosure `test 3 [.tagged 7, .tagged 11]).header)
      [.long (taggedWord 13)] block rfl rfl (by decide) (by decide)
  have exactValues : targets = [.long (taggedWord 7), .long (taggedWord 11)] := by
    match targets with
    | [x, y] =>
      have one := (read 0 _ x rfl rfl).target_unique ⟨.tagged 7 (by decide), trivial⟩
      have two := (read 1 _ y rfl rfl).target_unique ⟨.tagged 11 (by decide), trivial⟩
      exact by rw [one, two]
    | [] | [_] | _ :: _ :: _ :: _ => simp at len
  subst targets
  exact ⟨m, _, done, step, applyCall,
    block.exists_applyOneExclusiveRelease (by nofun) (by decide) (.refl done _)⟩

#assert_axioms firstCall countedUnderApplications CountedApplicationsRefine.withPrefixes
end CertiLeanTest.Closure.UnderApplication
