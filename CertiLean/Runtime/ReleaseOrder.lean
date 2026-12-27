/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Release

/-!
# The deletion worklist in any order

`SynchronousReleaseStep` takes the first item of the worklist, the depth-first order of the
source semantics. `lean_del_core` of Lean's runtime follows another order: it decrements every
object field of the object it frees as it reads it and queues only the fields whose count
reaches zero. `SynchronousReleaseAnyStep` takes any item of the worklist, so the worklist is a
multiset, and `SynchronousReleaseAny` is its reflexive-transitive closure.

For every worklist and state, the order does not matter:

* `SynchronousReleaseStep.unique`: a step on the first item is deterministic (an uncounted
  object admits `uncounted` and `nonfinal`, which reach the same state);
  `SynchronousReleaseStep.comm`: steps on two different items commute, with the same children
  and the same final state;
* `SynchronousReleaseAnyStep.diamond`: two steps from the same worklist and state reach the same
  state and permuted worklists, or each can be followed by the other to the same state and
  permuted worklists;
* `SynchronousReleaseAny.synchronousRelease`: a run in any order to the empty worklist gives the
  depth-first run `SynchronousRelease` to the same final state, and
  `SynchronousRelease.synchronousReleaseAny` is the converse;
* `SynchronousReleaseAny.final_unique` and `SynchronousRelease.final_unique`: two runs to the
  empty worklist from the same worklist and state end in the same state;
  `SynchronousReleaseAny.perm`: a run in any order to the empty worklist gives one from every
  permutation of the worklist, to the same final state; `SynchronousReleaseAny.after`: and one
  after every first step; `SynchronousReleaseAny.enabled`: every item of its worklist has a step.

The item lemmas behind them: `SynchronousReleaseStep.cons` (the children a step prepends do not
depend on the rest of the worklist), `heap_other` (a step changes only the object at the address
its item names), `transfer` and `determined` (a step depends only on that object), with
`State.ext`. The run theorems tile the diamond along a run, by induction on its number of steps.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- One iteration of the synchronous deletion worklist on any of its items: the worklist is a
permutation of `item :: rest` and `SynchronousReleaseStep` processes `item` first. -/
inductive SynchronousReleaseAnyStep :
    List Value → State → List Value → State → Prop where
  | step {worklist rest worklist' : List Value} {item : Value} {state state' : State}
      (hperm : worklist.Perm (item :: rest))
      (hstep : SynchronousReleaseStep (item :: rest) state worklist' state') :
      SynchronousReleaseAnyStep worklist state worklist' state'

/-- Reflexive-transitive execution of the synchronous deletion worklist in any order. -/
inductive SynchronousReleaseAny :
    List Value → State → List Value → State → Prop where
  | refl (worklist : List Value) (state : State) :
      SynchronousReleaseAny worklist state worklist state
  | tail {worklist worklist' worklist'' : List Value} {state state' state'' : State}
      (hstep : SynchronousReleaseAnyStep worklist state worklist' state')
      (hrest : SynchronousReleaseAny worklist' state' worklist'' state'') :
      SynchronousReleaseAny worklist state worklist'' state''

/-- Two states are equal when their locals, heap lookups and allocation frontiers are. -/
theorem State.ext {state other : State} (hlocals : state.locals = other.locals)
    (hheap : ∀ address, state.heap address = other.heap address)
    (hnext : state.next = other.next) : state = other := by
  obtain ⟨locals, heap, next⟩ := state
  obtain ⟨locals', heap', next'⟩ := other
  simp only at hlocals hheap hnext
  subst hlocals hnext
  rw [funext hheap]

namespace SynchronousReleaseStep

variable {item : Value} {rest : List Value} {worklist worklist' : List Value}
  {state state' other other' : State}

/-- A step on `item :: rest` prepends to `rest` children that do not depend on `rest`: the same
step on `item :: rest'` prepends them to `rest'`. -/
theorem cons (hstep : SynchronousReleaseStep (item :: rest) state worklist state') :
    ∃ children, worklist = children ++ rest ∧
      ∀ rest', SynchronousReleaseStep (item :: rest') state (children ++ rest') state' := by
  cases hstep with
  | tagged => exact ⟨[], rfl, fun _ => .tagged _ _ _⟩
  | uncounted hlookup hreferences => exact ⟨[], rfl, fun _ => .uncounted hlookup hreferences⟩
  | nonfinal hlookup hdecrement => exact ⟨[], rfl, fun _ => .nonfinal hlookup hdecrement⟩
  | final hlookup hfinal hchildren => exact ⟨_, rfl, fun _ => .final hlookup hfinal hchildren⟩

/-- A step keeps the locals and the allocation frontier. -/
theorem locals_next (hstep : SynchronousReleaseStep worklist state worklist' state') :
    state'.locals = state.locals ∧ state'.next = state.next := by
  cases hstep <;> exact ⟨rfl, rfl⟩

/-- A step on `item` keeps the object at every address that `item` does not name. -/
theorem heap_other {address : Address}
    (hstep : SynchronousReleaseStep (item :: rest) state worklist state')
    (hne : item ≠ .heap address) : state'.heap address = state.heap address := by
  cases hstep with
  | tagged | uncounted => rfl
  | nonfinal | final =>
      simp only [State.replaceObject, Heap.insert, State.eraseObject, Heap.erase]
      split
      · next same => exact absurd (congrArg Value.heap same).symm hne
      · rfl

/-- A step on `item :: rest` is also a step, to the same worklist, from every state with the
same object at the address that `item` names. -/
theorem transfer (hstep : SynchronousReleaseStep (item :: rest) state worklist state')
    (hagree : ∀ address, item = .heap address → other.heap address = state.heap address) :
    ∃ other', SynchronousReleaseStep (item :: rest) other worklist other' := by
  cases hstep with
  | tagged => exact ⟨_, .tagged _ _ _⟩
  | uncounted hlookup hreferences =>
      exact ⟨_, .uncounted ((hagree _ rfl).trans hlookup) hreferences⟩
  | nonfinal hlookup hdecrement =>
      exact ⟨_, .nonfinal ((hagree _ rfl).trans hlookup) hdecrement⟩
  | final hlookup hfinal hchildren =>
      exact ⟨_, .final ((hagree _ rfl).trans hlookup) hfinal hchildren⟩

/-- Two steps on `item :: rest` from states with the same object at the address that `item`
names reach the same worklist and the same object at that address. An uncounted object admits
both `uncounted` and `nonfinal`, which agree: its non-final decrement keeps the object. -/
theorem determined (hstep : SynchronousReleaseStep (item :: rest) state worklist state')
    (hother : SynchronousReleaseStep (item :: rest) other worklist' other')
    (hagree : ∀ address, item = .heap address → other.heap address = state.heap address) :
    worklist' = worklist ∧
      ∀ address, item = .heap address → other'.heap address = state'.heap address := by
  have uncounted : ∀ {object : HeapObject} {references : RefCount},
      object.header.references = .uncounted →
        object.header.references.decrementNonfinal = some references →
          object.withReferences references = object := by
    intro object references hreferences hdecrement
    obtain ⟨⟨_, _, _⟩, _⟩ := object
    simp only at hreferences
    subst hreferences
    cases hdecrement
    rfl
  have nonfinal : ∀ {references next : RefCount},
      references.Final → references.decrementNonfinal = some next → False := by
    intro references next hfinal hdecrement
    cases hfinal <;> simp [RefCount.decrementNonfinal] at hdecrement
  cases hstep with
  | tagged =>
      cases hother
      exact ⟨rfl, fun _ h => nomatch h⟩
  | uncounted hlookup hreferences =>
      cases hother with
      | uncounted => exact ⟨rfl, hagree⟩
      | nonfinal hlookup' hdecrement =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          refine ⟨rfl, fun _ h => ?_⟩
          cases h
          simp [State.replaceObject, hlookup, uncounted hreferences hdecrement]
      | final hlookup' hfinal =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          rw [hreferences] at hfinal
          cases hfinal
  | nonfinal hlookup hdecrement =>
      cases hother with
      | uncounted hlookup' hreferences =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          refine ⟨rfl, fun _ h => ?_⟩
          cases h
          simp [State.replaceObject, hlookup', uncounted hreferences hdecrement]
      | nonfinal hlookup' hdecrement' =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          obtain rfl := Option.some.inj (hdecrement'.symm.trans hdecrement)
          refine ⟨rfl, fun _ h => ?_⟩
          cases h
          simp [State.replaceObject]
      | final hlookup' hfinal =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          exact (nonfinal hfinal hdecrement).elim
  | final hlookup hfinal hchildren =>
      cases hother with
      | uncounted hlookup' hreferences =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          rw [hreferences] at hfinal
          cases hfinal
      | nonfinal hlookup' hdecrement =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          exact (nonfinal hfinal hdecrement).elim
      | final hlookup' _ hchildren' =>
          obtain rfl := Option.some.inj (hlookup'.symm.trans ((hagree _ rfl).trans hlookup))
          obtain rfl := Option.some.inj (hchildren'.symm.trans hchildren)
          refine ⟨rfl, fun _ h => ?_⟩
          cases h
          simp [State.eraseObject]

/-- `SynchronousReleaseStep` is deterministic on its first item: two steps on `item :: rest`
from the same state reach the same worklist and the same state. -/
theorem unique (hstep : SynchronousReleaseStep (item :: rest) state worklist state')
    (hother : SynchronousReleaseStep (item :: rest) state worklist' other') :
    worklist' = worklist ∧ other' = state' := by
  obtain ⟨hworklist, hself⟩ := hstep.determined hother fun _ _ => rfl
  refine ⟨hworklist, State.ext ?_ (fun address => ?_) ?_⟩
  · rw [hother.locals_next.1, hstep.locals_next.1]
  · by_cases haddress : item = .heap address
    · exact hself address haddress
    · rw [hother.heap_other haddress, hstep.heap_other haddress]
  · rw [hother.locals_next.2, hstep.locals_next.2]

/-- Steps on two different items commute: after the step on `first`, the step on `second` with
the same children, and after the step on `second`, the step on `first` with the same children,
reach the same state, for every rest of the worklist. -/
theorem comm {first second : Value} {firstChildren secondChildren : List Value}
    {firstState secondState : State}
    (hfirst : ∀ rest, SynchronousReleaseStep (first :: rest) state (firstChildren ++ rest) firstState)
    (hsecond :
      ∀ rest, SynchronousReleaseStep (second :: rest) state (secondChildren ++ rest) secondState)
    (hne : first ≠ second) :
    ∃ final,
      (∀ rest, SynchronousReleaseStep (second :: rest) firstState (secondChildren ++ rest) final) ∧
        ∀ rest, SynchronousReleaseStep (first :: rest) secondState (firstChildren ++ rest) final := by
  have hfirstOther : ∀ address, second = .heap address →
      firstState.heap address = state.heap address :=
    fun _ h => (hfirst []).heap_other fun h' => hne (h'.trans h.symm)
  have hsecondOther : ∀ address, first = .heap address →
      secondState.heap address = state.heap address :=
    fun _ h => (hsecond []).heap_other fun h' => hne (h.trans h'.symm)
  obtain ⟨final, hfinal⟩ := (hsecond []).transfer hfirstOther
  obtain ⟨final', hfinal'⟩ := (hfirst []).transfer hsecondOther
  obtain ⟨children, hchildren, hall⟩ := hfinal.cons
  obtain ⟨children', hchildren', hall'⟩ := hfinal'.cons
  simp only [List.append_nil] at hchildren hchildren'
  subst hchildren hchildren'
  have heq : final' = final := by
    refine State.ext ?_ (fun address => ?_) ?_
    · rw [hfinal'.locals_next.1, (hsecond []).locals_next.1, hfinal.locals_next.1,
        (hfirst []).locals_next.1]
    · by_cases hone : first = .heap address
      · have hsecondNe : second ≠ .heap address := fun h => hne (hone.trans h.symm)
        rw [((hfirst []).determined hfinal' hsecondOther).2 address hone,
          hfinal.heap_other hsecondNe]
      · by_cases htwo : second = .heap address
        · rw [((hsecond []).determined hfinal hfirstOther).2 address htwo,
            hfinal'.heap_other hone]
        · rw [hfinal'.heap_other hone, (hsecond []).heap_other htwo, hfinal.heap_other htwo,
            (hfirst []).heap_other hone]
    · rw [hfinal'.locals_next.2, (hsecond []).locals_next.2, hfinal.locals_next.2,
        (hfirst []).locals_next.2]
  exact ⟨final, hall, heq ▸ hall'⟩

end SynchronousReleaseStep

/-- The diamond of the deletion worklist as a multiset: two steps from the same worklist and
state either process the same item, and then reach the same state and worklists that are
permutations of each other, or process different items, and then each can still be taken after
the other, both orders reaching the same state and worklists that are permutations of each
other. -/
theorem SynchronousReleaseAnyStep.diamond {worklist firstWorklist secondWorklist : List Value}
    {state firstState secondState : State}
    (hfirst : SynchronousReleaseAnyStep worklist state firstWorklist firstState)
    (hsecond : SynchronousReleaseAnyStep worklist state secondWorklist secondState) :
    (firstWorklist.Perm secondWorklist ∧ firstState = secondState) ∨
      ∃ final firstNext secondNext,
        SynchronousReleaseAnyStep firstWorklist firstState firstNext final ∧
          SynchronousReleaseAnyStep secondWorklist secondState secondNext final ∧
            firstNext.Perm secondNext := by
  rcases hfirst with ⟨hfirstPerm, hfirstStep⟩
  rename_i firstRest first
  rcases hsecond with ⟨hsecondPerm, hsecondStep⟩
  rename_i secondRest second
  obtain ⟨firstChildren, rfl, hfirstAll⟩ := hfirstStep.cons
  obtain ⟨secondChildren, rfl, hsecondAll⟩ := hsecondStep.cons
  have hperm : (first :: firstRest).Perm (second :: secondRest) :=
    hfirstPerm.symm.trans hsecondPerm
  by_cases hsame : first = second
  · subst hsame
    obtain ⟨hchildren, rfl⟩ := (hfirstAll secondRest).unique (hsecondAll secondRest)
    refine .inl ⟨?_, rfl⟩
    rw [hchildren]
    exact hperm.cons_inv.append_left firstChildren
  · have hmember : second ∈ firstRest :=
      (List.mem_cons.mp (hperm.symm.subset (List.mem_cons_self ..))).resolve_left
        (Ne.symm hsame)
    have hfirstRest := List.perm_cons_erase hmember
    have hsecondRest : secondRest.Perm (first :: firstRest.erase second) :=
      (hperm.symm.trans ((hfirstRest.cons first).trans (.swap _ _ _))).cons_inv
    obtain ⟨final, hsecondAfter, hfirstAfter⟩ := SynchronousReleaseStep.comm hfirstAll hsecondAll hsame
    refine .inr ⟨final, _, _, .step ((hfirstRest.append_left _).trans List.perm_middle)
      (hsecondAfter _), .step ((hsecondRest.append_left _).trans List.perm_middle)
      (hfirstAfter _), ?_⟩
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _

/-- No step starts from the empty worklist. -/
theorem SynchronousReleaseAnyStep.false_of_nil {worklist' : List Value} {state state' : State}
    (hstep : SynchronousReleaseAnyStep [] state worklist' state') : False := by
  cases hstep with
  | step hperm _ => simpa using hperm.length_eq

/-- `SynchronousReleaseAny` with its number of steps, the measure of the inductions below. -/
private inductive Steps : Nat → List Value → State → List Value → State → Prop where
  | refl (worklist : List Value) (state : State) : Steps 0 worklist state worklist state
  | tail {count : Nat} {worklist worklist' worklist'' : List Value} {state state' state'' : State}
      (hstep : SynchronousReleaseAnyStep worklist state worklist' state')
      (hrest : Steps count worklist' state' worklist'' state'') :
      Steps (count + 1) worklist state worklist'' state''

private theorem SynchronousReleaseAny.steps {worklist worklist' : List Value} {state state' : State}
    (hrelease : SynchronousReleaseAny worklist state worklist' state') :
    ∃ count, Steps count worklist state worklist' state' := by
  induction hrelease with
  | refl => exact ⟨0, .refl _ _⟩
  | tail hstep _ ih =>
      obtain ⟨count, hrest⟩ := ih
      exact ⟨count + 1, .tail hstep hrest⟩

private theorem Steps.any {count : Nat} {worklist worklist' : List Value} {state state' : State}
    (hsteps : Steps count worklist state worklist' state') :
    SynchronousReleaseAny worklist state worklist' state' := by
  induction hsteps with
  | refl => exact .refl _ _
  | tail hstep _ ih => exact .tail hstep ih

private theorem Steps.perm {count : Nat} {worklist worklist' : List Value} {state final : State}
    (hsteps : Steps count worklist state [] final) (hperm : worklist'.Perm worklist) :
    Steps count worklist' state [] final := by
  cases hsteps with
  | refl => rw [hperm.eq_nil]; exact .refl _ _
  | tail hstep hrest =>
      rcases hstep with ⟨hstepPerm, hstep⟩
      exact .tail (.step (hperm.trans hstepPerm) hstep) hrest

/-- After any step of a run to the empty worklist, a run of one step less reaches the same final
state: the diamond of `SynchronousReleaseAnyStep.diamond`, tiled along the run. -/
private theorem Steps.after {count : Nat} {worklist worklist' : List Value}
    {state state' final : State}
    (hsteps : Steps (count + 1) worklist state [] final)
    (hstep : SynchronousReleaseAnyStep worklist state worklist' state') :
    Steps count worklist' state' [] final := by
  induction count generalizing worklist state worklist' state' with
  | zero =>
      cases hsteps with
      | tail hfirst hrest =>
          rcases hfirst.diamond hstep with ⟨hperm, rfl⟩ | ⟨_, _, _, hnext, _, _⟩
          · exact hrest.perm hperm.symm
          · cases hrest
            exact hnext.false_of_nil.elim
  | succ count ih =>
      cases hsteps with
      | tail hfirst hrest =>
          rcases hfirst.diamond hstep with ⟨hperm, rfl⟩ | ⟨_, _, _, hnext, hnext', hperm⟩
          · exact hrest.perm hperm.symm
          · exact .tail hnext' ((ih hrest hnext).perm hperm.symm)

/-- In a run to the empty worklist, every item of the worklist can be processed first. -/
private theorem Steps.enabled {count : Nat} {worklist : List Value} {item : Value}
    {state final : State} (hsteps : Steps count worklist state [] final) (hmember : item ∈ worklist)
    (rest : List Value) :
    ∃ worklist' state', SynchronousReleaseStep (item :: rest) state worklist' state' := by
  induction count generalizing worklist state with
  | zero =>
      cases hsteps
      cases hmember
  | succ count ih =>
      cases hsteps with
      | tail hfirst hrest =>
          rcases hfirst with ⟨hperm, hstep⟩
          rename_i processedRest processed
          obtain ⟨children, rfl, hall⟩ := hstep.cons
          by_cases hsame : item = processed
          · subst hsame
            exact ⟨_, _, hall rest⟩
          · have hrestMember : item ∈ children ++ processedRest :=
              List.mem_append_right _ <|
                (List.mem_cons.mp (hperm.subset hmember)).resolve_left hsame
            obtain ⟨_, _, hnext⟩ := ih hrest hrestMember
            obtain ⟨_, hback⟩ := hnext.transfer fun _ h =>
              (hstep.heap_other fun h' => hsame (h.trans h'.symm)).symm
            exact ⟨_, _, hback⟩

/-- Two runs to the empty worklist from the same worklist and state, the first counted, end in
the same state. -/
private theorem Steps.final_unique {count : Nat} {worklist : List Value}
    {state final final' : State} (hsteps : Steps count worklist state [] final)
    (hother : SynchronousReleaseAny worklist state [] final') : final' = final := by
  induction count generalizing worklist state with
  | zero =>
      cases hsteps
      cases hother with
      | refl => rfl
      | tail hstep _ => exact hstep.false_of_nil.elim
  | succ count ih =>
      cases hother with
      | refl =>
          cases hsteps with
          | tail hstep _ => exact hstep.false_of_nil.elim
      | tail hstep hrest => exact ih (hsteps.after hstep) hrest

/-- A run of the deletion worklist in any order from `worklist` to the empty worklist gives a run
in any order, to the same final state, from every permutation `worklist'` of `worklist`. -/
theorem SynchronousReleaseAny.perm {worklist worklist' : List Value} {state final : State}
    (hrelease : SynchronousReleaseAny worklist state [] final)
    (hperm : worklist'.Perm worklist) : SynchronousReleaseAny worklist' state [] final := by
  obtain ⟨_, hsteps⟩ := hrelease.steps
  exact (hsteps.perm hperm).any

/-- A run in any order to the empty worklist gives, after any first step, a run in any order to the
same final state. -/
theorem SynchronousReleaseAny.after {worklist worklist' : List Value} {state state' final : State}
    (hrelease : SynchronousReleaseAny worklist state [] final)
    (hstep : SynchronousReleaseAnyStep worklist state worklist' state') :
    SynchronousReleaseAny worklist' state' [] final := by
  obtain ⟨count, hsteps⟩ := hrelease.steps
  cases count with
  | zero =>
      cases hsteps
      exact hstep.false_of_nil.elim
  | succ count => exact (hsteps.after hstep).any

/-- When a run in any order takes a worklist to the empty worklist, every item of the worklist has
a step, before every rest. -/
theorem SynchronousReleaseAny.enabled {worklist : List Value} {item : Value} {state final : State}
    (hrelease : SynchronousReleaseAny worklist state [] final) (hmember : item ∈ worklist)
    (rest : List Value) :
    ∃ worklist' state', SynchronousReleaseStep (item :: rest) state worklist' state' := by
  obtain ⟨_, hsteps⟩ := hrelease.steps
  exact hsteps.enabled hmember rest

/-- A run of the deletion worklist in any order to the empty worklist gives the depth-first run
of `SynchronousRelease` from the same worklist and state to the same final state, for every
worklist and state. -/
theorem SynchronousReleaseAny.synchronousRelease {worklist : List Value} {state final : State}
    (hrelease : SynchronousReleaseAny worklist state [] final) :
    SynchronousRelease worklist state [] final := by
  obtain ⟨count, hsteps⟩ := hrelease.steps
  clear hrelease
  induction count generalizing worklist state with
  | zero =>
      cases hsteps
      exact .refl _ _
  | succ count ih =>
      cases worklist with
      | nil =>
          cases hsteps with
          | tail hstep _ => exact hstep.false_of_nil.elim
      | cons item rest =>
          obtain ⟨_, _, hstep⟩ := hsteps.enabled (List.mem_cons_self ..) rest
          exact .tail hstep (ih (hsteps.after (.step (.refl _) hstep)))

/-- A depth-first run of the deletion worklist is a run in any order. -/
theorem SynchronousRelease.synchronousReleaseAny {worklist worklist' : List Value}
    {state state' : State} (hrelease : SynchronousRelease worklist state worklist' state') :
    SynchronousReleaseAny worklist state worklist' state' := by
  induction hrelease with
  | refl => exact .refl _ _
  | tail hstep _ ih =>
      refine .tail ?_ ih
      have hcons := hstep
      cases hcons <;> exact .step (.refl _) hstep

/-- Two runs of the deletion worklist in any order from the same worklist and state to the empty
worklist end in the same state. -/
theorem SynchronousReleaseAny.final_unique {worklist : List Value} {state final final' : State}
    (hrelease : SynchronousReleaseAny worklist state [] final)
    (hother : SynchronousReleaseAny worklist state [] final') : final = final' := by
  obtain ⟨_, hsteps⟩ := hrelease.steps
  exact (hsteps.final_unique hother).symm

/-- Two depth-first runs of the deletion worklist from the same worklist and state to the empty
worklist end in the same state. -/
theorem SynchronousRelease.final_unique {worklist : List Value} {state final final' : State}
    (hrelease : SynchronousRelease worklist state [] final)
    (hother : SynchronousRelease worklist state [] final') : final = final' :=
  hrelease.synchronousReleaseAny.final_unique hother.synchronousReleaseAny

end CertiLean.Runtime
