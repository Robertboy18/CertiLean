/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Contract.OwnedBig

/-!
# The owned locals through the modeled externs

Every step of a modeled extern (`Source.Model.Prim`) keeps the owned and borrowed locals
`OwnedLocalsReady owned borrowed`. The externs change the heap only at big numbers, which an owned
local reaches only when they are saturated:

* `OwnedLocalsReady.not_reaches_bigAt`: the owned locals reach only saturated big numbers
  (`State.BigAt`);
* `OwnedLocalsReady.replaceUnreached`: the replacement of an object that the owned locals do not
  reach by a single-threaded or saturated one with the same payload keeps `OwnedLocalsReady`;
* `OwnedLocalsReady.incrementBig` and `OwnedLocalsReady.decrementNonfinalBig`: so do an increment
  and a non-final decrement of a big number;
* `Source.Model.Prim.ownedLocalsReady`: so does every step of `Source.Model.Prim`. A literal
  result is `OwnedLocalsReady.literal`, a built `Int` is a fresh big number
  (`OwnedLocalsReady.allocateUnnamed`), a retained argument of an `Int` remainder or of `Nat.mod`
  by the tagged zero is `OwnedLocalsReady.incrementBig`, and `Int.natAbs` of a heap argument is an
  increment and a non-final decrement of it.

At a count at the bound an increment saturates (`RefCount.increment` gives `.stuck`), which
`OwnedLocalsReady` allows, and a saturated object stays as it is. Every result holds for every
program, state and step.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean Lean.Compiler.LCNF

/-- The owned locals reach a big number only when it is saturated: a big number is not
`Payload.Cascades` (`OwnedLocalsReady.not_reaches`). -/
theorem OwnedLocalsReady.not_reaches_bigAt {closures : Bool} {owned borrowed : List FVarId}
    {state : State} {address : Address} (ready : OwnedLocalsReady owned borrowed state closures)
    (big : state.BigAt address) : Reaches state (owned.filterMap state.read) address →
      ∀ object, state.heap address = some object → object.header.references = .stuck :=
  ready.not_reaches fun _ lookup => by
    obtain ⟨_, payload⟩ := big.2 lookup
    rw [payload]
    unfold Payload.Cascades
    rintro (⟨_, _, _, same⟩ | ⟨_, _, _, _, same, _⟩ | ⟨⟨⟩, _⟩ | ⟨⟨⟩, _⟩ | ⟨_, same, _⟩) <;>
      cases same

/-- **The replacement of an unreached object keeps the owned locals.** Replacing an object that
the owned locals do not reach by a single-threaded or saturated object with the same payload
keeps `OwnedLocalsReady`: it keeps the locals, every reached object and the names in the heap. -/
theorem OwnedLocalsReady.replaceUnreached {closures : Bool} {owned borrowed : List FVarId}
    {state : State} {address : Address} {object replacement : HeapObject}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (lookup : state.heap address = some object)
    (unreached : ¬ Reaches state (owned.filterMap state.read) address)
    (payload : replacement.payload = object.payload)
    (counted : replacement.header.references.SingleOrStuck) :
    OwnedLocalsReady owned borrowed (state.replaceObject address replacement) closures := by
  refine ready.kept (fun _ _ => rfl) (fun {holder _} reached found => ?_)
    (fun _ _ => Nat.le_of_eq (State.heapRefs_replaceObject lookup payload))
    (State.replaceObject_heapBelowNext _ _ _ _ ready.2.1 lookup)
    (State.SingleOrStuckHeap.replaceCounted ready.2.2.1 counted)
    (State.FieldsBelowNext.replaceObject ready.2.2.2.1 lookup payload)
  have other : holder ≠ address := fun same => unreached (same ▸ reached)
  simpa [State.replaceObject, Heap.insert, other] using found

/-- **An increment of a big number keeps the owned locals.** A nonpersistent increment of a value
that is a big number at each of its heap addresses keeps `OwnedLocalsReady`: it keeps a saturated
object and replaces an unreached one (`OwnedLocalsReady.replaceUnreached`). -/
theorem OwnedLocalsReady.incrementBig {closures : Bool} {owned borrowed : List FVarId}
    {state later : State} {value : Value} {count : Nat} {check : Bool}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (step : Increment value count check false state later)
    (big : ∀ address, value = .heap address → state.BigAt address) :
    OwnedLocalsReady owned borrowed later closures := by
  cases step with
  | taggedChecked => exact ready
  | heap lookup =>
    rcases ready.2.2.1 _ _ lookup with stuck | ⟨references, single⟩
    · rw [stuck, show RefCount.stuck.increment count = .stuck from rfl, ← stuck,
        State.replaceObject_withReferences_self lookup]
      exact ready
    refine ready.replaceUnreached lookup (fun reaches => ?_) rfl
      ((ready.2.2.1 _ _ lookup).increment count)
    have stuck := ready.not_reaches_bigAt (big _ rfl) reaches _ lookup
    rw [single] at stuck
    cases stuck

/-- **A non-final decrement of a big number keeps the owned locals.** A nonpersistent non-final
decrement of a value that is a big number at each of its heap addresses keeps `OwnedLocalsReady`:
it keeps a saturated count and lowers a single-threaded one
(`OwnedLocalsReady.replaceUnreached`). -/
theorem OwnedLocalsReady.decrementNonfinalBig {closures : Bool} {owned borrowed : List FVarId}
    {state later : State} {value : Value} {check : Bool} {objects : Option Nat}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (step : DecrementNonfinal value check false objects state later)
    (big : ∀ address, value = .heap address → state.BigAt address) :
    OwnedLocalsReady owned borrowed later closures := by
  cases step with
  | taggedChecked => exact ready
  | heap lookup decrement =>
    rcases ready.2.2.1 _ _ lookup with stuck | ⟨current, single⟩
    · rw [stuck] at decrement
      simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      rw [← stuck, State.replaceObject_withReferences_self lookup]
      exact ready
    have unreached : ¬ Reaches state (owned.filterMap state.read) _ := fun reaches => by
      have stuck := ready.not_reaches_bigAt (big _ rfl) reaches _ lookup
      rw [single] at stuck
      cases stuck
    rw [single] at decrement
    rcases current with _ | _ | current
    · simp [RefCount.decrementNonfinal] at decrement
    · simp [RefCount.decrementNonfinal] at decrement
    · simp only [RefCount.decrementNonfinal, Option.some.injEq] at decrement
      subst decrement
      exact ready.replaceUnreached lookup unreached rfl (.inr ⟨current + 1, rfl⟩)

/-- **The modeled externs keep the owned locals.** Every step of `Source.Model.Prim` keeps
`OwnedLocalsReady owned borrowed`: a literal result is `OwnedLocalsReady.literal`, a built `Int`
is a fresh big number (`OwnedLocalsReady.allocateUnnamed`), a retained argument of an `Int`
remainder or of `Nat.mod` by the tagged zero represents a big number (`Source.Model.IntRep.bigAt`,
`Source.Model.NatRep.bigAt`) and is `OwnedLocalsReady.incrementBig`, `Int.natAbs` of a heap
argument is `OwnedLocalsReady.incrementBig` and `OwnedLocalsReady.decrementNonfinalBig` before
its literal result, and the other steps keep the state. -/
theorem _root_.CertiLean.Source.Model.Prim.ownedLocalsReady {closures : Bool}
    {owned borrowed : List FVarId} {name : Name} {values : List Value} {state later : State}
    {result : Value} (ready : OwnedLocalsReady owned borrowed state closures)
    (step : Source.Model.Prim name values state later result) :
    OwnedLocalsReady owned borrowed later closures := by
  induction step with
  | natAdd _ _ literal | natSub _ _ literal | natMul _ _ literal | natDiv _ _ literal
    | natLand _ _ literal | natLor _ _ literal | natXor _ _ literal
    | natShiftRight _ _ _ literal =>
      exact ready.literal literal
  | intOfNat _ evaluated =>
      rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
      · exact ready
      · exact ready.allocateUnnamed (fun _ => rfl) ⟨1, rfl⟩
  | intArith reps eval evaluated =>
      unfold Source.Model.IntOp.Result at evaluated
      split at evaluated
      · rename_i retained
        exact ready.incrementBig evaluated.2
          (fun _ same => by
            cases same
            exact (Source.Model.IntOp.rep_of_retained? retained reps eval).bigAt ready.2.1)
      · rcases evaluated with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact ready
        · exact ready.allocateUnnamed (fun _ => rfl) ⟨1, rfl⟩
  | @natMod _ _ _ _ dividendValue _ _ rep _ evaluated =>
      unfold Source.Model.NatModResult at evaluated
      split at evaluated
      · rename_i address retained
        have dividend : dividendValue = Value.heap address := by
          unfold Source.Model.natModRetained? at retained
          split at retained
          · cases retained
            rfl
          · cases retained
        subst dividend
        exact ready.incrementBig evaluated.2 (fun _ same => by
            cases same
            exact rep.bigAt ready.2.1)
      · exact ready.literal evaluated
  | intNatAbs rep kept literal =>
      refine OwnedLocalsReady.literal ?_ literal
      unfold Source.Model.NatAbsKept at kept
      split at kept
      · split at kept
        · obtain ⟨middle, increment, drop⟩ := kept
          have big := rep.bigAt ready.2.1
          refine OwnedLocalsReady.decrementNonfinalBig
            (ready.incrementBig increment fun _ same => by cases same; exact big) drop
            (fun _ same => by
              cases same
              exact big.kept (increment.keepsBigBelow ready.2.1).2.1)
        · subst kept
          exact ready
      · subst kept
        exact ready
  | cAlias _ _ _ inner => exact inner ready
  | _ => exact ready

end CertiLean.Runtime
