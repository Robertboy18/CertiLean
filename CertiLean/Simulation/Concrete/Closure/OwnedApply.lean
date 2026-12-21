/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.Application
import CertiLean.Simulation.Concrete.Closure.OwnedBody

/-!
# Applications that keep owned locals ready

`ApplicationsKeepReady applyClosure` is the premise of a closure application in a run on owned
locals (`ClosureOwnedBodyReady.apply`): every application of `applyClosure` returns a result that
forms an `ArgumentsReady` worklist with any values `frame` that formed one with its closure and
arguments. The claims of bodies whose owned head applies closures take it at the matched
applications `MatchedApplyClosure call` of the call relation `call`. The counts after an
application are in their range (`CountsFit 0`) by the C relation of its final state.

* `ApplicationsKeepCounts`: applications that raise no count; the applications that keep the
  state meet it (`applicationsKeepCounts_tagged`), and they keep every room below that of a new
  count (`ApplicationsKeepCounts.keepsRoom`);
* `CountsFit.eraseObject`: erasing an object keeps the room of the counts;
* `ArgumentsReady.eraseExclusiveClosure`: erasing an exclusive closure that a worklist names
  moves its fixed arguments into the worklist (through `ReachesWith.of_eraseClosure`);
* `CallsKeepReady`: calls that keep a worklist ready, also with the applied exclusive closure
  erased; `CallsKeepReadyOn kept`: the same where the arguments may also hold values that meet
  `kept`, such as big numbers, beside the worklist (`CallsKeepReady.on` with no such value). The
  exclusive applications of such calls keep their values ready beside those values
  (`MatchedApplyClosure.keepsReadyOn_exclusive`, `MatchedApplyClosure.keepsReady_exclusive`).

`Closure/OwnedApplyCalls.lean` proves both premises at the matched applications of every call
relation from premises on its calls.
-/
namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- Erasing an object keeps `CountsFit`: every lookup in the erased state is a lookup in the state
before. -/
theorem CountsFit.eraseObject {headroom : Nat} {source : CertiLean.Runtime.State}
    (fits : CountsFit headroom source) (address : CertiLean.Runtime.Address) :
    CountsFit headroom (source.eraseObject address) :=
  fun _ _ lookup => fits _ _ (CertiLean.Runtime.State.eraseObject_heap_some lookup).2

/-- `ApplicationsKeepCounts applyClosure`: an application of `applyClosure` raises no count. Every
object of the final heap is either an object of the heap before whose count has at least the room
it had there, or a new object with the single-threaded count one. -/
def ApplicationsKeepCounts
    (applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃closure values state finalState result⦄,
    applyClosure closure values state finalState result →
    ∀ address kept, finalState.heap address = some kept →
      (∃ object, state.heap address = some object ∧
        ∀ n, object.header.references.IncrementFits n →
          kept.header.references.IncrementFits n) ∨
      (state.heap address = none ∧ kept.header.references = .singleThreaded 1)

/-- The applications that keep the state and return a tagged word raise no count. -/
theorem applicationsKeepCounts_tagged :
    ApplicationsKeepCounts fun _ _ state finalState result =>
      finalState = state ∧ ∃ word, result = .tagged word := by
  intro _ _ _ _ _ applied address kept lookup
  obtain ⟨same, _⟩ := applied
  subst same
  exact Or.inl ⟨kept, lookup, fun _ room => room⟩

/-- Applications that raise no count keep every room that a new count has: an application from a
state whose counts have room for `room` increments to a state whose counts fit ends in a state
whose counts have room for `room` increments. -/
theorem ApplicationsKeepCounts.keepsRoom
    {applyClosure : CertiLean.Runtime.Value → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (keeps : ApplicationsKeepCounts applyClosure) {room : Nat} (small : room + 1 < 2 ^ 31) :
    ∀ ⦃closure values state finalState result⦄,
      applyClosure closure values state finalState result →
        CountsFit room state → CountsFit 0 finalState → CountsFit room finalState := by
  intro _ _ _ _ _ applied fits _ address kept lookup
  rcases keeps applied address kept lookup with ⟨object, before, roomKept⟩ | ⟨_, single⟩
  · exact roomKept room (fits address object before)
  · rw [single]
    show 1 + room < 2 ^ 31
    rw [Nat.add_comm]
    exact small

end CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLean.Runtime

/-- What the fixed arguments of an erased exclusive closure and the rest of a worklist reach in
the erased state, the closure and the rest reached before. -/
theorem ReachesWith.of_eraseClosure {state : State} {address : Address} {object : HeapObject}
    {function : Lean.Name} {arity : Nat} {fixedArgs rest : List Value}
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (payload : object.payload = .closure function arity fixedArgs) {target : Address}
    (reaches : Reaches (state.eraseObject address) (fixedArgs ++ rest) target) :
    Reaches state (.heap address :: rest) target := by
  induction reaches with
  | root member =>
    rcases List.mem_append.mp member with fixed | inRest
    · exact .closureField (.root (by simp)) lookup (.inr ⟨1, single⟩) payload fixed
    · exact .root (List.mem_cons_of_mem _ inRest)
  | field _ found single' payload' member reached =>
    exact .field reached (State.eraseObject_heap_some found).2 single' payload' member
  | closureField _ found single' payload' member reached =>
    exact .closureField reached (State.eraseObject_heap_some found).2 single' payload' member
  | arrayElement flag => cases flag

/-- Erasing an exclusive closure that a worklist names moves its fixed arguments into the
worklist. -/
theorem ArgumentsReady.eraseExclusiveClosure {state : State} {address : Address}
    {object : HeapObject} {function : Lean.Name} {arity : Nat} {fixedArgs rest : List Value}
    (lookup : state.heap address = some object)
    (single : object.header.references = .singleThreaded 1)
    (payload : object.payload = .closure function arity fixedArgs)
    (ready : ArgumentsReady (.heap address :: rest) state true) :
    ArgumentsReady (fixedArgs ++ rest) (state.eraseObject address) true := by
  obtain ⟨release, belowNext, singleHeap, fieldsBelow⟩ := ready
  have below : address < state.next := belowNext address object lookup
  have erasedRefs : ∀ target, (state.eraseObject address).heapRefs target +
      fixedArgs.count (.heap target) = state.heapRefs target := by
    intro target
    have counted := State.heapRefs_eraseObject (arrays := false) (address := target) lookup below
    rw [payload] at counted
    exact counted
  have once : (Value.heap address :: rest).count (.heap address) + state.heapRefs address ≤ 1 := by
    obtain ⟨found, found_eq, counted⟩ := release address (.root (by simp))
    rw [lookup] at found_eq
    obtain rfl := Option.some.inj found_eq
    rcases counted with uncounted | stuck | ⟨references, refs, _, bound⟩
    · rw [single] at uncounted; cases uncounted
    · rw [single] at stuck; cases stuck
    · rw [single] at refs; cases refs; exact bound
  rw [List.count_cons_self] at once
  have erasedBelow := State.eraseObject_heapBelowNext state address belowNext
  have erasedFree : (state.eraseObject address).heapRefs address = 0 := by
    have counted := erasedRefs address; omega
  have fixedFree : fixedArgs.count (.heap address) = 0 := by
    have counted := erasedRefs address; omega
  have ne : ∀ {target}, Reaches (state.eraseObject address) (fixedArgs ++ rest) target →
      target ≠ address := by
    intro target reaches same
    cases reaches with
    | root member =>
      rw [same] at member
      rcases List.mem_append.mp member with fixed | inRest
      · have pos := List.count_pos_iff.mpr fixed; omega
      · have pos := List.count_pos_iff.mpr inRest; omega
    | field _ found _ payload' member =>
      rw [same] at member
      have refs := State.refsTo_le_heapRefs (arrays := false) (address := address) found
        (erasedBelow _ _ found)
      rw [payload'] at refs
      simp only [Payload.refsTo] at refs
      have pos := List.count_pos_iff.mpr member; omega
    | closureField _ found _ payload' member =>
      rw [same] at member
      have refs := State.refsTo_le_heapRefs (arrays := false) (address := address) found
        (erasedBelow _ _ found)
      rw [payload'] at refs
      simp only [Payload.refsTo] at refs
      have pos := List.count_pos_iff.mpr member; omega
    | arrayElement flag => cases flag
  refine ⟨?_, erasedBelow, fun _ _ found => singleHeap _ _ (State.eraseObject_heap_some found).2,
    fun found pos => fieldsBelow (State.eraseObject_heap_some found).2 pos⟩
  intro target reaches
  have targetNe := ne reaches
  obtain ⟨found, found_lookup, counted⟩ :=
    release target (ReachesWith.of_eraseClosure lookup single payload reaches)
  refine ⟨found, by simpa [State.eraseObject, Heap.erase, targetNe] using found_lookup, ?_⟩
  rcases counted with uncounted | stuck | ⟨references, refs, cascades, bound⟩
  · exact .inl uncounted
  · exact .inr (.inl stuck)
  · refine .inr (.inr ⟨references, refs, cascades, ?_⟩)
    have moved := erasedRefs target
    have sub := (List.sublist_cons_self (Value.heap address) rest).count_le (Value.heap target)
    rw [List.count_append]
    omega

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- `CallsKeepReady call`: every call of `call` whose arguments form an `ArgumentsReady` worklist
with a frame returns a result that forms one with the frame; `erased` names the exclusive closure
being applied, which stays in place during the call and is erased on both sides. -/
def CallsKeepReady (call : Lean.Name → List CertiLean.Runtime.Value →
    CertiLean.Runtime.State → CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) :
    Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    ∀ (erased : Option CertiLean.Runtime.Address) (frame : List CertiLean.Runtime.Value),
      (∀ address, erased = some address → returnState.heap address = state.heap address) →
      CertiLean.Runtime.ArgumentsReady (arguments ++ frame)
          (erased.elim state state.eraseObject) true →
        CertiLean.Runtime.ArgumentsReady (result :: frame)
          (erased.elim returnState returnState.eraseObject) true

/-- `CallsKeepReadyOn kept call`: `CallsKeepReady` where the arguments of a call may also hold
values `big` that meet `kept` in the state of the call, beside the values `ready` that form, with
`frame`, an `ArgumentsReady` worklist. -/
def CallsKeepReadyOn (kept : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop) : Prop :=
  ∀ ⦃function arguments state returnState result⦄,
    call function arguments state returnState result →
    ∀ (ready big : List CertiLean.Runtime.Value) (erased : Option CertiLean.Runtime.Address)
      (frame : List CertiLean.Runtime.Value), arguments.Perm (ready ++ big) →
      (∀ value ∈ big, kept state value) →
      (∀ address, erased = some address → returnState.heap address = state.heap address) →
      CertiLean.Runtime.ArgumentsReady (ready ++ frame)
          (erased.elim state state.eraseObject) true →
        CertiLean.Runtime.ArgumentsReady (result :: frame)
          (erased.elim returnState returnState.eraseObject) true

/-- `CallsKeepReady` is `CallsKeepReadyOn` where no value meets `kept`, so `big` is empty. -/
theorem CallsKeepReady.on
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReady call) : CallsKeepReadyOn (fun _ _ => False) call := by
  intro _ _ _ _ _ called ready big erased frame perm bigs inPlace argumentsReady
  obtain rfl : big = [] := List.eq_nil_iff_forall_not_mem.mpr bigs
  rw [List.append_nil] at perm
  exact calls called erased frame inPlace
    ⟨argumentsReady.1.perm (perm.symm.append_right frame), argumentsReady.2⟩

/-- An exclusive application of calls that keep worklists ready beside values `big` that meet
`kept`, whose calls leave the closure in place, keeps its values ready beside them. -/
theorem MatchedApplyClosure.keepsReadyOn_exclusive
    {kept : CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReadyOn kept call) {closure : CertiLean.Runtime.Value}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (applied :
      CertiLean.Runtime.exclusiveApplyClosure call closure values state finalState result)
    (inPlace : ∀ (address : CertiLean.Runtime.Address) name callArguments returnState returned,
      closure = .heap address → call name callArguments state returnState returned →
        returnState.heap address = state.heap address)
    (ready big frame : List CertiLean.Runtime.Value) (perm : values.Perm (ready ++ big))
    (bigs : ∀ value ∈ big, kept state value)
    (argumentsReady : CertiLean.Runtime.ArgumentsReady (closure :: ready ++ frame) state true) :
    CertiLean.Runtime.ArgumentsReady (result :: frame) finalState true := by
  obtain ⟨address, object, function, fixedArgs, returnState, rfl, lookup, single, payload, _, _,
    called, rfl⟩ := applied
  have moved := CertiLean.Runtime.ArgumentsReady.eraseExclusiveClosure lookup single payload
    (rest := ready ++ frame) argumentsReady
  rw [← List.append_assoc] at moved
  exact calls called (fixedArgs ++ ready) big (some address) frame
    (by rw [List.append_assoc]; exact perm.append_left fixedArgs) bigs
    (fun _ same => by cases same; exact inPlace _ _ _ _ _ rfl called) moved

/-- An exclusive application of calls that keep worklists ready, whose calls leave the closure
in place, keeps its values ready (`keepsReadyOn_exclusive` with no further values). -/
theorem MatchedApplyClosure.keepsReady_exclusive
    {call : Lean.Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop}
    (calls : CallsKeepReady call) {closure : CertiLean.Runtime.Value}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (applied :
      CertiLean.Runtime.exclusiveApplyClosure call closure values state finalState result)
    (inPlace : ∀ (address : CertiLean.Runtime.Address) name callArguments returnState returned,
      closure = .heap address → call name callArguments state returnState returned →
        returnState.heap address = state.heap address)
    (frame : List CertiLean.Runtime.Value)
    (ready : CertiLean.Runtime.ArgumentsReady (closure :: values ++ frame) state true) :
    CertiLean.Runtime.ArgumentsReady (result :: frame) finalState true :=
  keepsReadyOn_exclusive calls.on applied inPlace values [] frame (by rw [List.append_nil])
    (fun _ member => nomatch member) ready

end CertiLean.CompCert.V318.Concrete.Runtime
