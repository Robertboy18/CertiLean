/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls
public import CertiLean.Simulation.Concrete.Closure.Spine

/-!
# Applications of calls that keep the shapes of the further values

The premise `ApplicationsKeepFrameShapes` of `SpineConstructors.applyClosure` at the matched
applications `MatchedApplyClosure call`, from a premise on the calls of `call`, for every call
relation:

* `ReachesWith.of_payloads`: a path survives into a state of single-threaded or saturated objects
  that keeps the payload of every object on it.
* `SynchronousRelease.keepsPayloads`: the release of the front of a ready worklist keeps the
  payload of every object that the rest reaches.
* `MatchedApplyClosure.keepsFrameShapes`: calls that keep the payloads of what the further values
  of the caller reach (`CallsKeepFrameShapes`) meet `ApplicationsKeepFrameShapes`. An exclusive
  application erases its closure, which no further value reaches, and runs the call on its fixed
  arguments; a shared one increments the fixed arguments, releases the closure and runs the call.
* `ReleasingWordCalls.keepsFrameShapes`: calls that release their arguments meet
  `CallsKeepFrameShapes`.
* `SpineConstructors.applyClosure_erased`: the spine value of an owned local that an application of
  owned locals leaves alone survives it.
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A path survives into a state of single-threaded or saturated objects that keeps, at its
address, the payload of every object that the worklist reaches there: by induction on the path,
each holder is reached in the later state, so it stays a single-threaded or saturated object with
the same fields. -/
theorem ReachesWith.of_payloads {state later : State} {worklist : List Value} {address : Address}
    (single : later.SingleOrStuckHeap)
    (kept : ∀ holder object, Reaches later worklist holder → state.heap holder = some object →
      ∃ object', later.heap holder = some object' ∧ object'.payload = object.payload)
    (reaches : Reaches state worklist address) : Reaches later worklist address := by
  induction reaches with
  | root member => exact .root member
  | field _ lookup _ payload member path =>
    obtain ⟨object', lookup', payload'⟩ := kept _ _ path lookup
    exact .field path lookup' (single _ _ lookup') (payload'.trans payload) member
  | closureField _ lookup _ payload member path =>
    obtain ⟨object', lookup', payload'⟩ := kept _ _ path lookup
    exact .closureField path lookup' (single _ _ lookup') (payload'.trans payload) member
  | element _ _ _ held => cases held

/-- **A release keeps the payloads of what the rest of a ready worklist reaches.** A synchronous
release from an `ArgumentsReady` worklist down to `rest` leaves `rest` ready, so every object that
`rest` reaches stays allocated, and a release changes no payload (`SynchronousRelease.shapesOf`). -/
theorem SynchronousRelease.keepsPayloads {closures : Bool} {worklist rest : List Value}
    {state later : State} (release : SynchronousRelease worklist state rest later)
    (ready : ArgumentsReady worklist state closures) {address : Address} {object : HeapObject}
    (reaches : Reaches state rest address) (lookup : state.heap address = some object) :
    ∃ object', later.heap address = some object' ∧ object'.payload = object.payload := by
  have after := ready.release release
  have kept : ∀ holder object, Reaches later rest holder → state.heap holder = some object →
      ∃ object', later.heap holder = some object' ∧ object'.payload = object.payload := by
    intro holder object path holderLookup
    obtain ⟨object', lookup', -⟩ := after.1 holder path
    obtain ⟨before, beforeLookup, payload, -⟩ := release.shapesOf holder object' lookup'
    rw [holderLookup] at beforeLookup
    cases beforeLookup
    exact ⟨object', lookup', payload⟩
  exact kept _ _ (ReachesWith.of_payloads after.2.2.1 kept reaches) lookup

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- `CallsKeepFrameShapes call`: every call of `call` whose arguments, in front of the further
values `frame` of the caller, form an `ArgumentsReady` worklist keeps, at its address, the payload
of every object that `frame` reaches. -/
def CallsKeepFrameShapes (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Runtime.ArgumentsReady (arguments ++ frame) state true →
      ∀ address object, CertiLean.Runtime.Reaches state frame address →
        state.heap address = some object →
        ∃ object', returnState.heap address = some object' ∧ object'.payload = object.payload

/-- **The matched applications of calls that keep the shapes of the further values keep them.**
An exclusive application runs the call on the fixed arguments of its closure from the state with
the closure erased, where the further values reach only allocated objects, so not the closure, and
the same objects with the same payloads; a shared one increments the fixed arguments, which keeps
every payload, and releases the closure, which keeps the payload of what the further values reach
(`SynchronousRelease.keepsPayloads`), before the call. -/
theorem MatchedApplyClosure.keepsFrameShapes
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepFrameShapes call) :
    ApplicationsKeepFrameShapes (MatchedApplyClosure call) := by
  intro _ values state _ result applied rest ready target targetObject reaches lookup
  have inFrame : ∀ (front : List CertiLean.Runtime.Value) holder,
      CertiLean.Runtime.Value.heap holder ∈ rest →
        CertiLean.Runtime.Value.heap holder ∈ front ++ rest :=
    fun _ _ member => List.mem_append_right _ member
  rcases applied with ⟨address, object, function, fixedArgs, rfl, closureLookup, one, payload, _, _,
      called⟩ |
    ⟨⟨address, object, function, fixedArgs, incremented, released, rfl, closureLookup, _,
      payload, _, _, increments, release, called⟩, _⟩
  · have erasedReady : CertiLean.Runtime.ArgumentsReady ((fixedArgs ++ values) ++ rest)
        (state.eraseObject address) true := by
      rw [List.append_assoc]
      exact CertiLean.Runtime.ArgumentsReady.eraseExclusiveClosure closureLookup one payload ready
    have kept : ∀ holder holderObject,
        CertiLean.Runtime.Reaches (state.eraseObject address) rest holder →
        state.heap holder = some holderObject →
          ∃ object', (state.eraseObject address).heap holder = some object' ∧
            object'.payload = holderObject.payload := by
      intro holder holderObject path holderLookup
      obtain ⟨_, erasedLookup, -⟩ := erasedReady.1 holder (path.mono (inFrame _))
      obtain ⟨-, before⟩ := CertiLean.Runtime.State.eraseObject_heap_some erasedLookup
      rw [holderLookup] at before
      cases before
      exact ⟨_, erasedLookup, rfl⟩
    have path := CertiLean.Runtime.ReachesWith.of_payloads erasedReady.2.2.1 kept reaches
    obtain ⟨erasedObject, erasedLookup, samePayload⟩ := kept target targetObject path lookup
    obtain ⟨object', returned, laterPayload⟩ :=
      calls called rest erasedReady target erasedObject path erasedLookup
    exact ⟨object', returned, laterPayload.trans samePayload⟩
  · have reached : ∀ fixed, CertiLean.Runtime.Value.heap fixed ∈ fixedArgs →
        CertiLean.Runtime.Reaches state (.heap address :: values ++ rest) fixed :=
      fun _ member => .closureField (.root (List.mem_cons_self ..)) closureLookup
        (ready.2.2.1 address object closureLookup) payload member
    have incrementedReady :=
      CertiLean.Runtime.ArgumentsReady.increments increments ready reached
    have front : CertiLean.Runtime.ArgumentsReady
        ([.heap address] ++ ((fixedArgs ++ values) ++ rest)) incremented true :=
      incrementedReady.perm (List.perm_iff_count.mpr fun _ => by
        simp only [List.count_append, List.count_cons, List.count_nil]
        omega)
    have away := release.append ((fixedArgs ++ values) ++ rest)
    have releasedReady : CertiLean.Runtime.ArgumentsReady ((fixedArgs ++ values) ++ rest)
        released true := front.release away
    obtain ⟨middleObject, middleLookup, middlePayload⟩ := increments.keepsPayloads lookup
    have middleReaches : CertiLean.Runtime.Reaches incremented rest target :=
      CertiLean.Runtime.ReachesWith.of_payloads incrementedReady.2.2.1
        (fun _ _ _ holderLookup => increments.keepsPayloads holderLookup) reaches
    have kept : ∀ holder holderObject, CertiLean.Runtime.Reaches released rest holder →
        incremented.heap holder = some holderObject →
          ∃ object', released.heap holder = some object' ∧
            object'.payload = holderObject.payload := by
      intro holder holderObject path holderLookup
      obtain ⟨object', releasedLookup, -⟩ := releasedReady.1 holder (path.mono (inFrame _))
      obtain ⟨_, beforeLookup, samePayload, -⟩ := release.shapesOf holder object' releasedLookup
      rw [holderLookup] at beforeLookup
      cases beforeLookup
      exact ⟨object', releasedLookup, samePayload⟩
    have path := CertiLean.Runtime.ReachesWith.of_payloads releasedReady.2.2.1 kept middleReaches
    obtain ⟨releasedObject, releasedLookup, releasedPayload⟩ :=
      kept target middleObject path middleLookup
    obtain ⟨object', returned, laterPayload⟩ :=
      calls called rest releasedReady target releasedObject path releasedLookup
    exact ⟨object', returned, laterPayload.trans (releasedPayload.trans middlePayload)⟩

/-- Releasing calls keep the shapes of the further values: the release of the arguments keeps the
payload of every object that the frame reaches. -/
theorem ReleasingWordCalls.keepsFrameShapes
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (releasing : ReleasingWordCalls call) : CallsKeepFrameShapes call := by
  intro _ _ _ _ _ called frame ready _ _ reaches lookup
  obtain ⟨release, -⟩ := releasing called
  exact (release.append frame).keepsPayloads ready reaches lookup

/-- Reinsert erased scalar arguments in call order and keep the other owned
locals as the caller frame. -/
theorem _root_.CertiLean.Runtime.OwnedLocalsReady.erasedFrame
    {owned borrowed consumed rest : List Lean.FVarId} {closure : Lean.FVarId}
    {state : CertiLean.Runtime.State} {closureValue : CertiLean.Runtime.Value}
    {values extra : List CertiLean.Runtime.Value}
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : values.Perm (consumed.filterMap state.read ++ extra))
    (erased : ∀ value ∈ extra, value = .erased) :
    CertiLean.Runtime.ArgumentsReady (closureValue :: values ++ rest.filterMap state.read) state true := by
  have unnamed : ∀ address, CertiLean.Runtime.Value.heap address ∉ extra :=
    fun _ inExtra => nomatch erased _ inExtra
  have front : (extra ++ owned.filterMap state.read).Perm
      (closureValue :: values ++ rest.filterMap state.read) := by
    have moved := perm.filterMap state.read
    rw [List.filterMap_append, List.filterMap_cons_some read] at moved
    refine List.perm_iff_count.mpr fun value => ?_
    have owns := List.perm_iff_count.mp moved value
    have counts := List.perm_iff_count.mp reads value
    simp only [List.count_append, List.count_cons] at owns counts ⊢
    omega
  exact ⟨CertiLean.Runtime.ReleaseReady.perm (ready.1.append_unnamed unnamed) front, ready.2.1,
    ready.2.2.1, ready.2.2.2.1⟩

/-- **The spine of an owned local that an application leaves alone survives it.** Under
`ApplicationsKeepFrameShapes`, an application of an owned closure to the values `values`, which are
the reads of the owned locals `consumed` and the erased values `extra` up to order (`owned` is a
permutation of `closure :: consumed ++ rest`), keeps the spine value of every local of `rest`, also
after the write of the result: the reads of `rest` are the further values of the application. -/
theorem SpineConstructors.applyClosure_erased {indices : List Nat}
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {owned borrowed consumed rest : List Lean.FVarId} {closure resultId other : Lean.FVarId}
    {state finalState : CertiLean.Runtime.State}
    {closureValue result tag : CertiLean.Runtime.Value}
    {values extra : List CertiLean.Runtime.Value}
    (keeps : ApplicationsKeepFrameShapes applyClosure)
    (ready : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : values.Perm (consumed.filterMap state.read ++ extra))
    (erased : ∀ value ∈ extra, value = .erased)
    (apply : applyClosure closureValue values state finalState result)
    (member : other ∈ rest) (otherRead : state.read other = some tag)
    (spine : SpineConstructors indices state tag) :
    SpineConstructors indices (finalState.write resultId result) tag := by
  exact (spine.applyClosure keeps apply (ready.erasedFrame perm read reads erased)
    (List.mem_filterMap.mpr ⟨other, member, otherRead⟩)).of_heap_eq
    (CertiLean.Runtime.State.write_heap _ _ _)

end CertiLean.CompCert.V318.Concrete.Runtime
