/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Closure.OwnedSteps
import CertiLean.Runtime.Contract.OwnedBig

/-!
# Closure applications beside big numbers

The application step of a closure body where an argument may be a big number that no owned local
reads, and the Nat arithmetic `let` that makes such a value.
-/

namespace CertiLean.Runtime

/-- `ApplicationsKeepReadyBig applyClosure`: `ApplicationsKeepReady` where the application values
may also hold big numbers `big` (each heap value of `big` is `State.BigAt`) beside the values
`ready` that form, with the closure and `frame`, an `ArgumentsReady` worklist. -/
def ApplicationsKeepReadyBig (applyClosure : Value → List Value → State → State → Value → Prop) :
    Prop :=
  ∀ ⦃closure values state finalState result⦄, applyClosure closure values state finalState result →
    ∀ ready big frame : List Value, values.Perm (ready ++ big) →
      (∀ value ∈ big, ∀ address, value = .heap address → state.BigAt address) →
      ArgumentsReady (closure :: ready ++ frame) state true →
      ArgumentsReady (result :: frame) finalState true

/-- `ApplicationsKeepReadyBig` gives `ApplicationsKeepReady` (no big values). -/
theorem ApplicationsKeepReadyBig.keepReady
    {applyClosure : Value → List Value → State → State → Value → Prop}
    (keeps : ApplicationsKeepReadyBig applyClosure) : ApplicationsKeepReady applyClosure :=
  fun _ values _ _ _ applied frame ready =>
    keeps applied values [] frame (by rw [List.append_nil])
      (fun _ member => nomatch member) ready

/-- The relation with no application meets `ApplicationsKeepReadyBig`. -/
theorem applicationsKeepReadyBig_empty : ApplicationsKeepReadyBig fun _ _ _ _ _ => False :=
  fun _ _ _ _ _ applied => applied.elim

/-- The applications that keep the state and return a tagged word meet `ApplicationsKeepReadyBig`. -/
theorem applicationsKeepReadyBig_tagged :
    ApplicationsKeepReadyBig fun _ _ state finalState result =>
      finalState = state ∧ ∃ word, result = .tagged word := by
  intro closure values state finalState result applied ready big frame _ _ argumentsReady
  obtain ⟨same, word, tagged⟩ := applied
  subst same tagged
  refine ⟨?_, argumentsReady.2⟩
  exact ReleaseReady.append_unnamed (extra := [.tagged word])
    (ReleaseReady.sub argumentsReady.1 fun value =>
      (List.sublist_append_right (closure :: ready) frame).count_le value)
    fun _ member => nomatch List.mem_singleton.mp member

/-- **The application step on owned locals beside big numbers.** `OwnedLocalsReady.applyClosure_erased`
at applications that meet `ApplicationsKeepReadyBig`, where the values may also hold the big
numbers `big` (each heap value of `big` is `State.BigAt`), which no owned local reads. -/
theorem OwnedLocalsReady.applyClosure_big
    {applyClosure : Value → List Value → State → State → Value → Prop}
    {owned borrowed consumed rest : List Lean.FVarId} {closure resultId : Lean.FVarId}
    {state finalState : State} {closureValue result : Value} {values extra big : List Value}
    (keeps : ApplicationsKeepReadyBig applyClosure)
    (ready : OwnedLocalsReady owned borrowed state true)
    (perm : owned.Perm (closure :: consumed ++ rest))
    (read : state.read closure = some closureValue)
    (reads : values.Perm (consumed.filterMap state.read ++ extra ++ big))
    (erased : ∀ value ∈ extra, value = .erased)
    (bigs : ∀ value ∈ big, ∀ address, value = .heap address → state.BigAt address)
    (apply : applyClosure closureValue values state finalState result)
    (kept : ∀ fvarId, finalState.read fvarId = state.read fvarId)
    (fresh : ∀ other ∈ rest, other.name ≠ resultId.name) :
    OwnedLocalsReady (resultId :: rest) [] (finalState.write resultId result) true := by
  have before : (extra ++ owned.filterMap state.read).Perm
      (closureValue :: (consumed.filterMap state.read ++ extra) ++ rest.filterMap state.read) := by
    have moved := perm.filterMap state.read
    rw [List.filterMap_append, List.filterMap_cons_some read, List.cons_append] at moved
    rw [List.cons_append]
    refine (moved.append_left extra).trans (List.perm_middle.trans (List.Perm.cons _ ?_))
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have after := keeps apply (consumed.filterMap state.read ++ extra) big (rest.filterMap state.read)
    reads bigs
    ⟨ReleaseReady.perm (ready.1.append_unnamed fun address member => nomatch erased _ member)
      before, ready.2.1, ready.2.2.1, ready.2.2.2.1⟩
  have locals : finalState.read = state.read := funext kept
  have resultValues : (resultId :: rest).filterMap (finalState.write resultId result).read =
      result :: rest.filterMap state.read := by
    rw [List.filterMap_cons_some (State.read_write_self _ _ _), State.filterMap_read_write fresh,
      locals]
  apply OwnedLocalsReady.of_arguments
  rw [resultValues]
  exact after.of_heap_eq rfl rfl

/-- **A natural-number arithmetic step keeps the owned locals beside a big number.** A step that
keeps the state and returns no heap reference, or allocates one fresh big number
(`HeapObject.initialMPZ`) and returns it, keeps `OwnedLocalsReady`
(`OwnedLocalsReady.allocateUnnamed`), and its result is a big number at every heap address it
names (`State.BigAt`). -/
theorem OwnedLocalsReady.natGrow {closures : Bool} {owned borrowed : List Lean.FVarId}
    {state finalState : State} {result : Value}
    (ready : OwnedLocalsReady owned borrowed state closures)
    (grows : (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
      ∃ n, (finalState, result) = state.allocate (HeapObject.initialMPZ n)) :
    OwnedLocalsReady owned borrowed finalState closures ∧
      ∀ address, result = .heap address → finalState.BigAt address := by
  rcases grows with ⟨rfl, unnamed⟩ | ⟨n, allocated⟩
  · exact ⟨ready, fun address named => absurd named (unnamed address)⟩
  · have first : finalState = (state.allocate (HeapObject.initialMPZ n)).1 :=
      congrArg Prod.fst allocated
    have second : result = (state.allocate (HeapObject.initialMPZ n)).2 :=
      congrArg Prod.snd allocated
    subst first second
    refine ⟨ready.allocateUnnamed (fun _ => rfl) ⟨1, rfl⟩, fun address named => ?_⟩
    obtain rfl : state.next = address := Value.heap.inj named
    exact state.allocate_bigAt rfl

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

/-- The allocation of a big number keeps room for increments by `headroom` in total when the count
1 of the new object has it (`1 + headroom < 2 ^ 31`). -/
theorem CountsFit.allocateMPZ {headroom : Nat} {state : CertiLean.Runtime.State}
    (fits : CountsFit headroom state) (room : 1 + headroom < 2 ^ 31) (n : Nat) :
    CountsFit headroom (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 := by
  intro address object lookup
  by_cases same : address = state.next
  · subst same
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    cases lookup
    exact room
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address same] at lookup
    exact fits address object lookup

/-- The state after a Nat arithmetic call (the same state with a result that names no heap address,
or one more big number) keeps the room of the counts. -/
theorem CountsFit.natGrow {headroom : Nat} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (fits : CountsFit headroom state) (room : 1 + headroom < 2 ^ 31)
    (grows : (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
      ∃ n, (finalState, result) = state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)) :
    CountsFit headroom finalState := by
  rcases grows with ⟨rfl, -⟩ | ⟨n, allocated⟩
  · exact fits
  · have first : finalState =
        (state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n)).1 :=
      congrArg Prod.fst allocated
    rw [first]
    exact fits.allocateMPZ room n

/-- **The fact after a Nat arithmetic `let` of a closure body.** From a state where `owned` and
`borrowed` are `OwnedLocalsReady` and the counts have room for `room`, a call that keeps the state or
allocates one big number, with its result written to a fresh local `resultId`, ends in a state
with the same facts, where every heap address that the result names is a big number. -/
theorem OwnedLocalsReady.natLetFact {owned borrowed : List Lean.FVarId} {room : Nat}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {resultId : Lean.FVarId}
    (holds : CertiLean.Runtime.OwnedLocalsReady owned borrowed state true ∧ CountsFit room state)
    (roomFits : 1 + room < 2 ^ 31)
    (grows : (finalState = state ∧ ∀ address, result ≠ .heap address) ∨
      ∃ n, (finalState, result) = state.allocate (CertiLean.Runtime.HeapObject.initialMPZ n))
    (freshOwned : ∀ other ∈ owned, other.name ≠ resultId.name)
    (freshBorrowed : ∀ other ∈ borrowed, other.name ≠ resultId.name) :
    (CertiLean.Runtime.OwnedLocalsReady owned borrowed (finalState.write resultId result) true ∧
        CountsFit room (finalState.write resultId result)) ∧
      ∀ address, result = .heap address → (finalState.write resultId result).BigAt address := by
  obtain ⟨grown, bigAt⟩ := holds.1.natGrow grows
  exact ⟨⟨grown.writeFresh freshOwned freshBorrowed,
    (holds.2.natGrow roomFits grows).write resultId result⟩, bigAt⟩

end CertiLean.CompCert.V318.Concrete.Runtime
