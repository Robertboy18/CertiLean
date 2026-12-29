/- Released under the Apache 2.0 license as described in the file LICENSE. -/

import CertiLean.Simulation.Concrete.Closure.DirectApplications
import CertiLean.EndToEnd.Closing.Closure.ReachedSteps
import CertiLean.EndToEnd.Closing.Counted.Initial
import CertiLean.Tactic.Axioms

/-! # A shared closure with two references to the same capture

The old closure has two owners. Two occurrences of the captured object
raise its count from two to four. The old closure stays live with count
one, while a fresh closure holds both occurrences and the new argument.
-/

namespace CertiLeanTest.Closure.SharedPrefix

open Lean CertiLean.Runtime

def child (n : Nat) := (HeapObject.initialClosure `g 1 []).withReferences (.singleThreaded n)
def parent (n : Nat) :=
  (HeapObject.initialClosure `f 4 [.heap 0, .heap 0]).withReferences (.singleThreaded n)
def first := (State.empty.allocateClosure `g 1 []).1
def captured := first.replaceObject 0 (child 2)
def built := (captured.allocateClosure `f 4 [.heap 0, .heap 0]).1
def start := built.replaceObject 1 (parent 2)
def copied := (start.allocateClosure `f 4 [.heap 0, .heap 0, .tagged 11]).1
def retained := (copied.replaceObject 0 (child 3)).replaceObject 0 (child 4)
def finish := retained.replaceObject 1 (parent 1)

theorem source : sharedUnderApply (.heap 1) [.tagged 11] start finish (.heap 2) :=
  ⟨1, parent 2, `f, 4, [.heap 0, .heap 0], copied, retained, parent 2,
    rfl, rfl, by nofun, rfl, by decide, by decide, by decide,
    ⟨rfl, by simp [allObjectValues, Value.IsObject]⟩,
    .cons (.heap (object := child 2) rfl)
      (.cons (.heap (object := child 3) rfl) (.nil _)), rfl, by nofun,
    .nonfinal (object := parent 2) (references := .singleThreaded 1) rfl rfl⟩

open CertiLean.CompCert.V318.Concrete.Runtime (DirectApplications MatchedApplyClosure)

private def observe (name : Name) (args : List Value) (s t : State) (v : Value) : Prop :=
  name = `f ∧ args = [.heap 0, .heap 0, .tagged 11, .tagged 13] ∧
    s.heap 0 = some (child 4) ∧ s.heap 1 = some (parent 1) ∧ s.heap 2 = none ∧
    t = s ∧ v = .tagged 13

/-- The copy accepts the last argument at any return bound. Its entry
sees the two aliases in order after the copy has been freed. The
shared closure stays live and only its count has changed. -/
theorem callCopy (bound : Nat) :
    DirectApplications observe bound (.heap 1) [.tagged 11] start finish (.heap 2) ∧
    DirectApplications observe bound (.heap 2) [.tagged 13] finish
      (finish.eraseObject 2) (.tagged 13) := by
  let saved := [Value.heap 0, Value.heap 0, Value.tagged 11]
  exact ⟨DirectApplications.sharedPrefix source, MatchedApplyClosure.direct
    (.inl ⟨2, HeapObject.initialClosure `f 4 saved, `f, saved, rfl, rfl, rfl, rfl,
      by decide, by decide, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩) bound⟩

/-- The last thread-shared reference would require the deletion loop.
It cannot use the rule requiring a nonfinal drop. -/
theorem rejectsLast {t result} :
    let old := (HeapObject.initialClosure `f 2 []).withReferences (.multiThreaded 1)
    let initial := first.replaceObject 0 old
    ¬ sharedUnderApply (.heap 0) [.tagged 11] initial t result := by
  intro old initial step
  obtain ⟨_, _, _, _, _, _, _, _, eq, lookup, _, payload, _, _, _, make, retain, present,
    nonfinal, _⟩ := step
  cases eq
  change some old = some _ at lookup
  cases lookup
  change Payload.closure `f 2 [] = _ at payload
  cases payload
  cases retain
  rw [make.state_eq] at present
  change some old = some _ at present
  cases present
  exact nonfinal .multiThreaded

open CertiLean.CompCert.V318 CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Runtime CertiLean.EmitC CertiLean.EndToEnd
open ClosureApplicationRuntimeLayer

private def code (_ : Name) : Concrete.Value := .pointer .one Offset.zero

private theorem retain {a : BlockAllocation} {m : Memory.State} {s : CertiLean.Runtime.State}
    {address : SourceAddress} {o : HeapObject}
    (ready : ClosureCallerReady dispatcherIds code a s m) (lookup : s.heap address = some o) :
    ∃ next, ClosureCallerReady dispatcherIds code a
      (s.replaceObject address (o.withReferences (o.header.references.increment 1))) next := by
  obtain ⟨next, _, rel, counts, _, keeps⟩ :=
    exists_fixedIncrements ready.1 ready.2.1 (.cons (.heap lookup) (.nil _))
      (.cons (EmbeddedValueRelation.heap_iff.mpr ⟨ready.1.heapAddressBelow lookup, rfl⟩) .nil)
  exact ⟨next, rel, counts, keeps _ (EmbeddedClosureHeapRelation.keepsIncrementZero code)
    ready.2.2⟩

private theorem ready (input : Closing.Input) :
    ∃ a m, ClosureCallerReady dispatcherIds code a start m := by
  obtain ⟨initial, init, _, a, objects, world⟩ := input.emptyInitialWorld
  have empty := (ClosureEntryReached.initial (code := code) init world).ready dispatcherIds
  have zero : a.sourceNext = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨_, h, _⟩ := world.2.2.2.2.2.2 0 positive
    cases h
  rw [zero] at empty
  obtain ⟨_, _, _, _, _, rel, counts, cells, v⟩ :=
    allocateCountedClosure (n := 1) (code := code) (f := `g) (saved := []) (targets := [])
      rfl empty.1 empty.2.1 empty.2.2 (fun _ h => nomatch h) .nil
      (by decide) (by simp [allObjectValues])
  obtain ⟨_, after⟩ := retain (s := first) (address := 0) (o := child 1) ⟨rel, counts, cells⟩ rfl
  obtain ⟨_, _, _, _, _, rel, counts, cells, _⟩ :=
    allocateCountedClosure (n := 4) (code := code) (f := `f) (saved := [.heap 0, .heap 0])
      rfl after.1 after.2.1 after.2.2 (fun _ h => nomatch h) (.cons v (.cons v .nil))
      (by decide) (by simp [allObjectValues, CertiLean.Runtime.Value.IsObject])
  obtain ⟨m, final⟩ := retain (s := built) (address := 1) (o := parent 1) ⟨rel, counts, cells⟩ rfl
  exact ⟨_, m, final⟩

/-- The actual count word in the C memory records both retains. -/
theorem target (input : Closing.Input) :
    ∃ a m done result later, ClosureCallerReady dispatcherIds code a start m ∧
      (withSharedPrefixes Interface.empty).externalCall
        (applyExternal LP64ClightContext.context applyOneArity)
        [.pointer (a.embedding 1) Offset.zero, .long (taggedWord 11)] m
        Interface.empty.emptyTrace result done ∧
      ClosureCallerReady dispatcherIds code later finish done ∧
      later.ValueRelation (.heap 2) result ∧
      done.load .int32 (later.embedding 0) 0 = some (.int 4) := by
  obtain ⟨a, m, before⟩ := ready input
  have runs := countedSharedUnderApplications (base := Interface.empty) (ids := dispatcherIds)
    (code := code) (fun _ => ⟨_, _, rfl⟩)
  obtain ⟨w, done, later, run, _, _, rel, counts, cells, _, result⟩ :=
    (runs _ _ _ _ _ source).2 applyOneArity rfl _ _ _ _ _ before.1 before.2.1 before.2.2
      (fun _ h => nomatch h) (fun _ h => nomatch h)
      (.cons (EmbeddedValueRelation.heap_iff.mpr
        ⟨before.1.heapAddressBelow (address := 1) (object := parent 2) rfl, rfl⟩)
        (.cons ⟨.tagged 11 (by decide), trivial⟩ .nil))
  obtain ⟨⟨rc, read, encodes⟩, _⟩ := counts 0 (child 4) rfl
  have four : rc = 4 := Int32.toInt_inj.mp (by rw [encodes.2]; rfl)
  subst four
  exact ⟨_, _, _, _, _, before, run, ⟨rel, counts, cells⟩, result, read⟩

#assert_axioms source callCopy rejectsLast target countedSharedUnderApplications
  countedDirectApplications

end CertiLeanTest.Closure.SharedPrefix
