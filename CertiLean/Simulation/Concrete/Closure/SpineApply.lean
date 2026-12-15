/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.Spine
import CertiLean.Simulation.Concrete.Closure.OwnedApplyCalls

/-!
# Applications of calls that keep the shapes of the further values

The premise `ApplicationsKeepFrameShapes` of `SpineConstructors.applyClosure` at the matched
applications `MatchedApplyClosure call`, from a premise on the calls of `call`, for every call
relation:

* `Increments.keepsPayloads`: increments keep every object, with its payload.
* `Reaches.of_payloads`: a path survives into a single-threaded state that keeps the payload of
  every object on it.
* `SynchronousRelease.keepsPayloads`: the release of the front of a ready worklist keeps the
  payload of every object that the rest reaches.
* `MatchedApplyClosure.keepsFrameShapes`: calls that keep the payloads of what the further values
  of the caller reach (`CallsKeepFrameShapes`) and take no object whose count has stopped
  (`CallsTakeCounted`) meet `ApplicationsKeepFrameShapes`. An exclusive application erases its
  closure, which no further value reaches, and runs the call on its fixed arguments; a shared one
  increments the fixed arguments, runs the call with the closure among the further values and
  decrements the closure, which stays allocated.
* `ReleasingWordCalls.keepsFrameShapes`: calls that release their arguments meet
  `CallsKeepFrameShapes`.
* `SpineConstructors.applyClosure_erased`: the spine value of an owned local that an application of
  owned locals leaves alone survives it.
-/

namespace CertiLean.Runtime

/-- Increments keep every object, with its payload: they change counts only. -/
theorem Increments.keepsPayloads {values : List Value} {state final : State}
    (steps : Increments values state final) {address : Address} {object : HeapObject}
    (lookup : state.heap address = some object) :
    ∃ object', final.heap address = some object' ∧ object'.payload = object.payload := by
  induction steps generalizing object with
  | nil => exact ⟨object, lookup, rfl⟩
  | @cons value values state middle final first _ ih =>
    cases value with
    | tagged => cases first; exact ih lookup
    | heap holder =>
      cases first with
      | heap found =>
        by_cases same : address = holder
        · subst same
          rw [lookup] at found
          cases found
          obtain ⟨object', finalLookup, payload⟩ := ih (Heap.insert_self _ _ _)
          exact ⟨object', finalLookup, payload⟩
        · exact ih (by simpa [State.replaceObject, Heap.insert, same] using lookup)
    | scalar => cases first

/-- A path survives into a single-threaded state that keeps, at its address, the payload of every
object that the worklist reaches there: by induction on the path, each holder is reached in the
later state, so it stays a single-threaded object with the same fields. -/
theorem Reaches.of_payloads {state later : State} {worklist : List Value} {address : Address}
    (single : later.SingleThreadedHeap)
    (kept : ∀ holder object, Reaches later worklist holder → state.heap holder = some object →
      ∃ object', later.heap holder = some object' ∧ object'.payload = object.payload)
    (reaches : Reaches state worklist address) : Reaches later worklist address := by
  induction reaches with
  | root member => exact .root member
  | field _ lookup _ payload member path =>
    obtain ⟨object', lookup', payload'⟩ := kept _ _ path lookup
    obtain ⟨_, counted⟩ := single _ _ lookup'
    exact .field path lookup' counted (payload'.trans payload) member
  | closureField _ lookup _ payload member path =>
    obtain ⟨object', lookup', payload'⟩ := kept _ _ path lookup
    obtain ⟨_, counted⟩ := single _ _ lookup'
    exact .closureField path lookup' counted (payload'.trans payload) member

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
  exact kept _ _ (Reaches.of_payloads after.2.2.1 kept reaches) lookup

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- `CallsKeepFrameShapes call`: every call of `call` whose arguments, in front of the further
values `frame` of the caller, form an `ArgumentsReady` worklist keeps, at its address, the payload
of every object that `frame` reaches; `erased` names the exclusive closure being applied, which
stays in place during the call and is erased on the side of the worklists. -/
def CallsKeepFrameShapes (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    ∀ erased : Option CertiLean.Runtime.Address,
      (∀ address, erased = some address → returnState.heap address = state.heap address) →
      ∀ frame : List CertiLean.Runtime.Value,
        CertiLean.Runtime.ArgumentsReady (arguments ++ frame)
          (erased.elim state state.eraseObject) true →
        ∀ address object, CertiLean.Runtime.Reaches (erased.elim state state.eraseObject)
            frame address → state.heap address = some object →
          ∃ object', returnState.heap address = some object' ∧ object'.payload = object.payload

/-- **The matched applications of calls that keep the shapes of the further values keep them.**
An exclusive application runs the call on the fixed arguments of its closure with the closure
erased on the side of the worklists, where the further values reach only allocated objects, so
not the closure, and the same objects with the same payloads; a shared one increments the fixed
arguments, which keeps every payload, runs the call with the closure among the further values and
decrements the closure, which stays allocated. -/
theorem MatchedApplyClosure.keepsFrameShapes
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepFrameShapes call) (counted : CallsTakeCounted call) :
    ApplicationsKeepFrameShapes (MatchedApplyClosure call) := by
  intro _ values state _ result applied rest ready target targetObject reaches lookup
  rcases applied with ⟨⟨address, object, function, fixedArgs, returnState, rfl, closureLookup, one,
      payload, _, _, called, rfl⟩, inPlace⟩ |
    ⟨⟨address, object, function, fixedArgs, incremented, returnState, rfl, closureLookup, _,
      payload, _, _, increments, called, decrement⟩, kept⟩
  · have erasedReady : CertiLean.Runtime.ArgumentsReady ((fixedArgs ++ values) ++ rest)
        (state.eraseObject address) true := by
      rw [List.append_assoc]
      exact CertiLean.Runtime.ArgumentsReady.eraseExclusiveClosure closureLookup one payload ready
    have inFrame : ∀ holder, CertiLean.Runtime.Value.heap holder ∈ rest →
        CertiLean.Runtime.Value.heap holder ∈ (fixedArgs ++ values) ++ rest :=
      fun _ member => List.mem_append_right _ member
    have kept : ∀ holder holderObject,
        CertiLean.Runtime.Reaches (state.eraseObject address) rest holder →
        state.heap holder = some holderObject →
          ∃ object', (state.eraseObject address).heap holder = some object' ∧
            object'.payload = holderObject.payload := by
      intro holder holderObject path holderLookup
      obtain ⟨_, erasedLookup, -⟩ := erasedReady.1 holder (path.mono inFrame)
      obtain ⟨-, before⟩ := CertiLean.Runtime.State.eraseObject_heap_some erasedLookup
      rw [holderLookup] at before
      cases before
      exact ⟨_, erasedLookup, rfl⟩
    have path := CertiLean.Runtime.Reaches.of_payloads erasedReady.2.2.1 kept reaches
    obtain ⟨_, erasedLookup, -⟩ := erasedReady.1 target (path.mono inFrame)
    have different := (CertiLean.Runtime.State.eraseObject_heap_some erasedLookup).1
    obtain ⟨object', returned, samePayload⟩ := calls called (some address)
      (fun _ same => by cases same; exact inPlace _ _ _ _ _ rfl called) rest erasedReady target
      targetObject path lookup
    exact ⟨object', (CertiLean.Runtime.Heap.erase_other returnState.heap address target
      different).trans returned, samePayload⟩
  · obtain ⟨references, single⟩ := ready.2.2.1 address object closureLookup
    have reached : ∀ fixed, CertiLean.Runtime.Value.heap fixed ∈ fixedArgs →
        CertiLean.Runtime.Reaches state (.heap address :: values ++ rest) fixed :=
      fun _ member => .closureField (.root (List.mem_cons_self ..)) closureLookup single payload
        member
    have incrementedReady := CertiLean.Runtime.ArgumentsReady.increments increments ready
      reached fun fixed found member lookup' =>
        counted called fixed found (List.mem_append_left _ member) lookup'
    have frame : CertiLean.Runtime.ArgumentsReady
        ((fixedArgs ++ values) ++ (.heap address :: rest)) incremented true :=
      incrementedReady.perm (List.perm_iff_count.mpr fun _ => by
        simp only [List.count_append, List.count_cons]
        omega)
    obtain ⟨middleObject, middleLookup, middlePayload⟩ := increments.keepsPayloads lookup
    obtain ⟨object', returned, samePayload⟩ := calls called none (fun _ none => nomatch none)
      (.heap address :: rest) frame target middleObject
      ((CertiLean.Runtime.Reaches.of_payloads incrementedReady.2.2.1
        (fun _ _ _ holderLookup => increments.keepsPayloads holderLookup) reaches).mono
        fun _ member => List.mem_cons_of_mem _ member) middleLookup
    cases decrement with
    | genericHeap _ release =>
      by_cases same : target = address
      · obtain ⟨finalObject, finalLookup⟩ := Option.isSome_iff_exists.mp (kept address rfl)
        obtain ⟨returnedObject, returnedLookup, finalPayload, _⟩ :=
          release.shapesOf address finalObject finalLookup
        rw [← same, returned] at returnedLookup
        cases returnedLookup
        exact ⟨finalObject, by rw [same]; exact finalLookup,
          finalPayload.trans (samePayload.trans middlePayload)⟩
      · exact ⟨object', (release.heap_of_kept (kept address rfl) same).trans returned,
          samePayload.trans middlePayload⟩

/-- Releasing calls keep the shapes of the further values: the release of the arguments keeps the
payload of every object that the frame reaches, also from the state with the applied closure
erased, where it takes the same steps and where the frame reaches only allocated objects, so not
the erased closure. -/
theorem ReleasingWordCalls.keepsFrameShapes
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (releasing : ReleasingWordCalls call) : CallsKeepFrameShapes call := by
  intro _ _ state returnState _ called erased _ frame ready target targetObject reaches lookup
  obtain ⟨-, release, -⟩ := releasing called
  cases erased with
  | none => exact (release.append frame).keepsPayloads ready reaches lookup
  | some address =>
    change CertiLean.Runtime.ArgumentsReady _ (state.eraseObject address) true at ready
    change CertiLean.Runtime.Reaches (state.eraseObject address) frame target at reaches
    obtain ⟨erasedRelease, -⟩ := (release.append frame).eraseObject_ready ready.1 ready.2.1
    obtain ⟨_, erasedLookup, -⟩ :=
      ready.1 target (reaches.mono fun _ member => List.mem_append_right _ member)
    have different := (CertiLean.Runtime.State.eraseObject_heap_some erasedLookup).1
    obtain ⟨object', returned, samePayload⟩ := erasedRelease.keepsPayloads ready reaches
      ((CertiLean.Runtime.Heap.erase_other state.heap address target different).trans lookup)
    exact ⟨object', (CertiLean.Runtime.Heap.erase_other returnState.heap address target
      different).symm.trans returned, samePayload⟩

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
  exact (spine.applyClosure keeps apply
    ⟨CertiLean.Runtime.ReleaseReady.perm (ready.1.append_unnamed unnamed) front, ready.2.1,
      ready.2.2.1, ready.2.2.2.1⟩
    (List.mem_filterMap.mpr ⟨other, member, otherRead⟩)).of_heap_eq
    (CertiLean.Runtime.State.write_heap _ _ _)

end CertiLean.CompCert.V318.Concrete.Runtime
