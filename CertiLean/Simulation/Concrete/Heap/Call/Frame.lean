/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Reset.Block

/-!
# Calls beside a reuse cell in the counted model

An object at an address `cell` that no other object reaches (`State.CellOut`) is left alone by
every run of the model: the run from the state without the cell ends at the state without the
cell, and the object goes back after it. Every result below is for every program, state, cell and
object.

* `CallFrameOut call`: the frame law of a call relation at such an object.
* `CallContractAround signature objects call`: `CallContract` from the fast-arm fact
  `ResetCellFact` of a reset block, keeping the reuse cell.
* `CallContract.around`: a call relation with the ownership contract and the frame law has the
  contract beside every reuse cell, for every signature, callee, cell, frame and state.
* `StepFrameKeep`, `EffectFrameKeep`, `CallFrameKeep`: the frame law of a step with a result, of
  a step with no result and of a call relation, with the reads and `State.CellOut` kept.
* `Primitives.LetFrame`, `Primitives.ReferenceEffectFrame`: the frame laws of the let primitives
  other than calls and of `dec` and `del`.
* `allocate_frameKeep`, `constructorAllocation_frameKeep` and one law for each other concrete
  operation of `model`: the projections, `isShared`, the setters, `setTag` and `inc`.
* `EvalLet.frameKeep`, `bindParams_frameKeep`: the frame law of one let step and of the binding
  of parameters.
* `Exec.frameKeep`: every returning run of the model at primitives and calls with the frame laws
  keeps the frame law, when no local is `.heap cell`.
* `closedCall_frameKeep`: the closed calls of every program keep the frame law, from the laws of
  the primitives.
* `CallFrameKeep.frameOut`: the frame law of runs gives `CallFrameOut`.
-/

@[expose] public section

namespace CertiLean.Runtime

open Lean

/-- `CallFrameOut call`: a call of `call` on `arguments` from `state`, where `cell` holds
`object`, the heap lies below `next`, no argument is `.heap cell`, no object other than the one
at `cell` has an edge to `cell`, and every other object has synchronous children (so every edge
is counted), is a call from `state.eraseObject cell` whose outcome has no object at `cell` and a
`next` at least that of `state`, with `object` put back at `cell`. -/
def CallFrameOut (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ (callee : Name) (arguments : List Value) (state state' : State) (result : Value)
    (cell : Address) (object : HeapObject),
    state.heap cell = some object → state.HeapBelowNext →
    (∀ value ∈ arguments, value ≠ .heap cell) →
    state.heapOwnedCountExcept [cell] cell = 0 →
    (∀ holder found, holder ≠ cell → state.heap holder = some found →
      ∃ children, found.payload.synchronousChildren? = some children) →
    call callee arguments state state' result →
    ∃ erased', call callee arguments (state.eraseObject cell) erased' result ∧
      erased'.heap cell = none ∧ state.next ≤ erased'.next ∧
      state' = { erased' with heap := erased'.heap.insert cell object }

/-- `CallContractAround signature objects call`: `CallContract` beside the reuse cell `cell` of
the fast arm of a reset block. A call of a callee with flags `flags` and cost `cost` from a state
at the fast-arm fact for the owned arguments and a frame `frame` (`ResetCellFact`, with no pending
field), with no argument `.heap cell`, room for `headroom + cost`, every argument allocated and no
unboxed scalar at a parameter of object type keeps the caller's reads and the object at `cell`,
returns a result other than `.heap cell`, at the fast-arm fact for the result and `frame`, with
room for `headroom`, and no unboxed scalar when the result has an object type. -/
def CallContractAround (signature : Name → Option (List Bool × Nat))
    (objects : Name → List Bool × Bool)
    (call : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ (callee : Name) (flags : List Bool) (cost : Nat) (arguments : List Value)
    (state state' : State) (result : Value) (frame : List Value) (headroom : Nat)
    (cell : Address),
    signature callee = some (flags, cost) → call callee arguments state state' result →
    CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact
      (ownedArguments flags arguments ++ frame) [] cell [] state →
    (∀ value ∈ arguments, value ≠ .heap cell) →
    CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost) state →
    (∀ address, Value.heap address ∈ arguments → (state.heap address).isSome) →
    ObjectArgumentsBoxed (objects callee).1 arguments → 1 + (headroom + cost) < 2 ^ 31 →
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧
        state'.heap cell = state.heap cell ∧ result ≠ .heap cell ∧
        CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact (result :: frame) [] cell []
          state' ∧
        CertiLean.CompCert.V318.Concrete.Runtime.CountsFit headroom state' ∧
        ((objects callee).2 = true → ∀ scalar, result ≠ .scalar scalar)

/-- Dropping the copies of `.heap cell` from `values` keeps the owning occurrences of every other
address, for all values. -/
theorem ownedAddressCount_filter_ne {address cell : Address} (other : address ≠ cell)
    (values : List Value) :
    ownedAddressCount address (values.filter fun value => value ≠ .heap cell) =
      ownedAddressCount address values := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      by_cases same : value = .heap cell
      · rw [same]
        have zero : (Value.heap cell).ownedAddressCount address = 0 := by
          simp [Value.ownedAddressCount, Ne.symm other]
        rw [List.filter_cons_of_neg (by simp), ih, ownedAddressCount_cons, zero, Nat.zero_add]
      · rw [List.filter_cons_of_pos (by simpa using same), ownedAddressCount_cons,
          ownedAddressCount_cons, ih]

/-- No object has an edge to an absent address when every object has present children, for every
state. -/
theorem heapOwnedCount_eq_zero_of_absent {state : State} {target : Address}
    (children : Source.Ownership.Invariant.ChildrenPresent state)
    (absent : state.heap target = none) : state.heapOwnedCount target = 0 := by
  have zero : ∀ source, state.heap.ownedContribution source target = 0 := by
    intro source
    unfold Heap.ownedContribution
    split
    · rfl
    · next object lookup =>
        obtain ⟨found, synchronous, presence⟩ := children source object lookup
        simp only [HeapObject.synchronousOwnedCount, synchronous]
        apply ownedAddressCount_eq_zero
        intro member
        have present := presence _ member
        simp [Source.Ownership.Invariant.PresentValue, absent] at present
  have bounded : ∀ bound, state.heap.ownedCountUpTo bound target = 0 := by
    intro bound
    induction bound with
    | zero => rfl
    | succ bound ih => simp only [Heap.ownedCountUpTo_succ, ih, zero]
  exact bounded state.next

/-- No object other than the reuse cell has an edge to it at the fast-arm fact of a reset block
with no pending field (`ResetCellFact`), for every frame, list of owned locals, cell and state:
`ResetCellsFact.cellEdges` at `[cell]`. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.cellEdges
    {frame : List Value} {owned : List FVarId} {cell : Address} {state : State}
    (holds : CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact frame owned cell [] state) :
    state.heapOwnedCountExcept [cell] cell = 0 :=
  CertiLean.CompCert.V318.Concrete.Runtime.ResetCellsFact.cellEdges (holds := holds)
    (List.mem_singleton_self cell)

/-- **The state without the reuse cell is at `Entry`.** At the fast-arm fact of a reset block
with no pending field (`ResetCellFact`), the state without the cell is at `Entry` for the values
of the owned locals and the frame, without the copies of `.heap cell`, and has present children
and a cascade heap, for every frame, list of owned locals, cell and state: the edges of the cell
are the ones the fact does not count, and only the cell may have an absent child. -/
theorem _root_.CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.eraseCell
    {frame : List Value} {owned : List FVarId} {cell : Address} {state : State}
    (holds : CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact frame owned cell [] state) :
    Source.Ownership.Invariant.Entry
        ((owned.filterMap state.read ++ frame).filter (fun value => value ≠ .heap cell))
        (state.eraseObject cell) (state.eraseObject cell) ∧
      Source.Ownership.Invariant.ChildrenPresent (state.eraseObject cell) ∧
      (state.eraseObject cell).CascadeHeap := by
  have covers : state.CoversExcept [cell] (owned.filterMap state.read ++ frame) [] := by
    simpa using holds.covers
  obtain ⟨object, lookup, _⟩ := holds.exclusive
  have cellBelow : cell < state.next := holds.below cell object lookup
  have noEdges := holds.cellEdges
  have erasedHeap : ∀ address, address ≠ cell →
      (state.eraseObject cell).heap address = state.heap address :=
    fun address other => Heap.erase_other state.heap cell address other
  have erasedOther : ∀ {address found}, (state.eraseObject cell).heap address = some found →
      address ≠ cell := by
    intro address found lookupE same
    subst same
    simp [State.eraseObject] at lookupE
  refine ⟨Source.Ownership.Invariant.Entry.refl ?_ ?_ ?_, ?_, ?_⟩
  · intro address found lookupE
    have other := erasedOther lookupE
    rw [erasedHeap address other] at lookupE
    exact holds.below address found lookupE
  · intro address found references lookupE counted
    have other := erasedOther lookupE
    rw [erasedHeap address other] at lookupE
    have bound := covers address found references lookupE counted
    rw [State.eraseObject_heapOwnedCount_except state address cellBelow,
      ownedAddressCount_filter_ne other]
    exact bound
  · intro address member
    obtain ⟨inTokens, keep⟩ := List.mem_filter.mp member
    have other : address ≠ cell := by
      intro same
      subst same
      simp at keep
    rw [erasedHeap address other]
    exact holds.live address inTokens
  · intro address found lookupE
    have other := erasedOther lookupE
    rw [erasedHeap address other] at lookupE
    obtain ⟨children, synchronous, presence⟩ := holds.present address found other lookupE
    refine ⟨children, synchronous, fun value member => ?_⟩
    have present := presence value member
    cases value with
    | tagged => trivial
    | scalar => exact present.elim
    | heap target =>
        have away : target ≠ cell := by
          intro same
          subst same
          have positive := Source.Ownership.Invariant.heapOwnedCountExcept_pos_of_mem
            holds.below (fun inCells => other (List.mem_singleton.mp inCells)) lookupE
            synchronous member
          omega
        show ((state.eraseObject cell).heap target).isSome
        rw [erasedHeap target away]
        exact present
  · intro address found lookupE
    have other := erasedOther lookupE
    rw [erasedHeap address other] at lookupE
    exact holds.cascade address found lookupE

/-- **The ownership contract beside a reuse cell.** A call relation with the ownership contract
(`CallContract`) and the frame law (`CallFrameOut`) has the contract at the fast-arm fact of a
reset block (`CallContractAround`), for every signature, object positions, callee, cell, frame,
room and state: the call runs from the state without the cell, where the frame without the token
is at `Entry`, and the cell goes back after it. The exclusive count of the cell and its owners
give that no object reaches the cell, and the present children after the call that no new edge
reaches it. -/
theorem CallContract.around {signature : Name → Option (List Bool × Nat)}
    {objects : Name → List Bool × Bool}
    {call : Name → List Value → State → State → Value → Prop}
    (contract : CallContract signature objects call) (frameLaw : CallFrameOut call) :
    CallContractAround signature objects call := by
  intro callee flags cost arguments state state' result frame headroom cell signature_eq run
    holds argumentsAway fits allocated boxedArguments bounded
  have covers : state.CoversExcept [cell] (ownedArguments flags arguments ++ frame) [] := by
    simpa using holds.covers
  have owners : state.CellsOwnedBy [cell] (ownedArguments flags arguments ++ frame) := by
    simpa using holds.owners
  obtain ⟨object, lookup, exclusive⟩ := holds.exclusive
  have cellBelow : cell < state.next := holds.below cell object lookup
  have argumentAway : ∀ value ∈ ownedArguments flags arguments, value ≠ .heap cell :=
    fun value member => argumentsAway value ((ownedArguments_sublist flags arguments).subset member)
  have ownedAway : ownedAddressCount cell (ownedArguments flags arguments) = 0 :=
    ownedAddressCount_eq_zero fun member => argumentAway _ member rfl
  have count : object.header.references.count? = some 1 := by
    rw [exclusive]
    rfl
  have atCell := covers cell object 1 lookup count
  obtain ⟨object₀, lookup₀, owned₀⟩ := owners cell (List.mem_singleton_self cell)
  rw [lookup] at lookup₀
  cases lookup₀
  have ownedOne := owned₀ 1 count
  rw [ownedAddressCount_append, ownedAway] at atCell ownedOne
  simp only [ownedAddressCount_nil] at atCell
  have noEdges : state.heapOwnedCountExcept [cell] cell = 0 := by omega
  have frameOne : ownedAddressCount cell frame = 1 := by omega
  obtain ⟨erased', erasedRun, gone, nextLe, rfl⟩ :=
    frameLaw callee arguments state state' result cell object lookup holds.below argumentsAway
      noEdges (fun holder found other lookupH =>
        let ⟨children, synchronous, _⟩ := holds.present holder found other lookupH
        ⟨children, synchronous⟩) run
  have erasedHeap : ∀ address, address ≠ cell →
      (state.eraseObject cell).heap address = state.heap address :=
    fun address other => Heap.erase_other state.heap cell address other
  have erasedOther : ∀ {address found}, (state.eraseObject cell).heap address = some found →
      address ≠ cell := by
    intro address found lookupE same
    subst same
    simp [State.eraseObject] at lookupE
  obtain ⟨erasedAll, erasedChildren, erasedCascade⟩ := holds.eraseCell
  -- the state without the cell is at `Entry` for the owned arguments and the frame without it
  have erasedEntry :
      Source.Ownership.Invariant.Entry
        (ownedArguments flags arguments ++ frame.filter (fun value => value ≠ .heap cell))
        (state.eraseObject cell) (state.eraseObject cell) := by
    have kept : (ownedArguments flags arguments).filter (fun value => value ≠ .heap cell) =
        ownedArguments flags arguments :=
      List.filter_eq_self.2 fun value member => by simpa using argumentAway value member
    simpa only [List.filterMap_nil, List.nil_append, List.filter_append, kept] using erasedAll
  have erasedFits :
      CertiLean.CompCert.V318.Concrete.Runtime.CountsFit (headroom + cost)
        (state.eraseObject cell) := by
    intro address found lookupE
    have other := erasedOther lookupE
    rw [erasedHeap address other] at lookupE
    exact fits address found lookupE
  have erasedAllocated : ∀ address, Value.heap address ∈ arguments →
      ((state.eraseObject cell).heap address).isSome := by
    intro address member
    have other : address ≠ cell := fun same => argumentsAway _ member (by rw [same])
    rw [erasedHeap address other]
    exact allocated address member
  obtain ⟨reads, entry', children', cascade', fits', boxedResult⟩ :=
    contract callee flags cost arguments (state.eraseObject cell) erased' result
      (frame.filter fun value => value ≠ .heap cell) headroom signature_eq erasedRun erasedEntry
      ⟨erasedChildren, erasedCascade⟩ erasedFits erasedAllocated boxedArguments bounded
  -- the cell goes back
  have resultAway : result ≠ .heap cell := by
    intro same
    have present := entry'.live cell (by rw [same]; exact List.mem_cons_self)
    rw [gone] at present
    exact absurd present (by simp)
  have resultZero : result.ownedAddressCount cell = 0 := by
    cases result with
    | heap target =>
        have other : target ≠ cell := fun same => resultAway (by rw [same])
        simp [Value.ownedAddressCount, other]
    | tagged => rfl
    | scalar => rfl
  have insertOther : ∀ address, address ≠ cell →
      erased'.heap.insert cell object address = erased'.heap address :=
    fun address other => Heap.insert_other erased'.heap cell address object other
  have afterBelow : cell < erased'.next := Nat.lt_of_lt_of_le cellBelow nextLe
  have edges : ∀ target,
      State.heapOwnedCountExcept { erased' with heap := erased'.heap.insert cell object } [cell]
          target = erased'.heapOwnedCount target := by
    intro target
    rw [← State.eraseObject_heapOwnedCount_except
      { erased' with heap := erased'.heap.insert cell object } target afterBelow]
    have back : (erased'.heap.insert cell object).erase cell = erased'.heap := by
      funext candidate
      by_cases same : candidate = cell
      · subst same
        rw [Heap.erase_self, gone]
      · rw [Heap.erase_other _ _ _ same, insertOther candidate same]
    simp only [State.eraseObject, State.heapOwnedCount, back]
  have cellEdges : erased'.heapOwnedCount cell = 0 :=
    heapOwnedCount_eq_zero_of_absent children' gone
  have resultFrame : ∀ address, address ≠ cell →
      ownedAddressCount address (result :: frame) =
        ownedAddressCount address (result :: frame.filter fun value => value ≠ .heap cell) := by
    intro address other
    simp only [ownedAddressCount_cons, ownedAddressCount_filter_ne other]
  refine ⟨fun fvarId => reads fvarId, ?_, resultAway, ?_, ?_, boxedResult⟩
  · show erased'.heap.insert cell object cell = state.heap cell
    rw [Heap.insert_self, lookup]
  · refine CertiLean.CompCert.V318.Concrete.Runtime.ResetCellFact.intro
      ?_ ?_ ⟨object, Heap.insert_self _ _ _, exclusive⟩ ?_ ?_ ?_ ?_
    · intro address found references lookupA counted
      simp only [List.filterMap_nil, List.nil_append, ownedAddressCount_nil, Nat.add_zero]
      rw [edges address]
      by_cases same : address = cell
      · subst same
        have found_eq : found = object := by
          have := lookupA
          simp only [Heap.insert_self] at this
          exact (Option.some.inj this).symm
        subst found_eq
        rw [count] at counted
        cases counted
        rw [ownedAddressCount_cons, resultZero, frameOne, cellEdges]
        omega
      · have lookupE : erased'.heap address = some found := by
          rw [← insertOther address same]
          exact lookupA
        have bound := entry'.covers address found references lookupE counted
        rw [resultFrame address same]
        simpa using bound
    · intro member inCells
      have same := List.mem_singleton.mp inCells
      subst same
      refine ⟨object, Heap.insert_self _ _ _, fun references counted => ?_⟩
      rw [count] at counted
      cases counted
      simp only [List.filterMap_nil, List.nil_append, ownedAddressCount_cons, resultZero,
        frameOne]
      exact Nat.le_refl _
    · intro address member
      simp only [List.filterMap_nil, List.nil_append] at member
      show (erased'.heap.insert cell object address).isSome
      by_cases same : address = cell
      · subst same
        simp
      · rw [insertOther address same]
        apply entry'.live address
        rcases List.mem_cons.mp member with head | inFrame
        · rw [head]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _
            (List.mem_filter.mpr ⟨inFrame, by simpa using fun equal => same (by cases equal; rfl)⟩)
    · intro address found lookupA
      show address < erased'.next
      by_cases same : address = cell
      · subst same
        exact afterBelow
      · change erased'.heap.insert cell object address = some found at lookupA
        rw [insertOther address same] at lookupA
        exact entry'.below address found lookupA
    · intro address found lookupA
      by_cases same : address = cell
      · rw [same] at lookupA
        change erased'.heap.insert cell object cell = some found at lookupA
        rw [Heap.insert_self] at lookupA
        rw [← Option.some.inj lookupA]
        exact holds.cascade cell object lookup
      · change erased'.heap.insert cell object address = some found at lookupA
        rw [insertOther address same] at lookupA
        exact cascade' address found lookupA
    · intro holder found other lookupA
      change erased'.heap.insert cell object holder = some found at lookupA
      rw [insertOther holder other] at lookupA
      obtain ⟨children, synchronous, presence⟩ := children' holder found lookupA
      refine ⟨children, synchronous, fun value member =>
        Source.Ownership.Invariant.PresentValue.mono (fun address present => ?_)
          (presence value member)⟩
      show (erased'.heap.insert cell object address).isSome
      by_cases same : address = cell
      · subst same
        simp
      · rw [insertOther address same]
        exact present
  · intro address found lookupA
    by_cases same : address = cell
    · rw [same] at lookupA
      change erased'.heap.insert cell object cell = some found at lookupA
      rw [Heap.insert_self] at lookupA
      rw [← Option.some.inj lookupA]
      exact (fits cell object lookup).mono (Nat.le_add_right headroom cost)
    · change erased'.heap.insert cell object address = some found at lookupA
      rw [insertOther address same] at lookupA
      exact fits' address found lookupA

open Lean.Compiler.LCNF

/-- `cell` holds `object`, the heap lies below `next`, no object other than the one at `cell`
has an edge to `cell`, and every other object has synchronous children, so every edge is
counted. -/
structure State.CellOut (state : State) (cell : Address) (object : HeapObject) : Prop where
  lookup : state.heap cell = some object
  belowNext : state.HeapBelowNext
  edges : state.heapOwnedCountExcept [cell] cell = 0
  synchronous : ∀ holder found, holder ≠ cell → state.heap holder = some found →
    ∃ children, found.payload.synchronousChildren? = some children

/-- The frame law of a step with a result, on the input values `inputs`. -/
def StepFrameKeep (inputs : List Value) (step step' : State → State → Value → Prop) : Prop :=
  ∀ (state state' : State) (result : Value) (cell : Address) (object : HeapObject),
    state.CellOut cell object → (∀ value ∈ inputs, value ≠ .heap cell) →
    step state state' result →
    ∃ erased', step' (state.eraseObject cell) erased' result ∧ erased'.heap cell = none ∧
      state.next ≤ erased'.next ∧ state' = { erased' with heap := erased'.heap.insert cell object } ∧
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ result ≠ .heap cell ∧
      state'.CellOut cell object

/-- The frame law of a step with no result, on the input values `inputs`. -/
def EffectFrameKeep (inputs : List Value) (step step' : State → State → Prop) : Prop :=
  ∀ (state state' : State) (cell : Address) (object : HeapObject),
    state.CellOut cell object → (∀ value ∈ inputs, value ≠ .heap cell) →
    step state state' →
    ∃ erased', step' (state.eraseObject cell) erased' ∧ erased'.heap cell = none ∧
      state.next ≤ erased'.next ∧ state' = { erased' with heap := erased'.heap.insert cell object } ∧
      (∀ fvarId, state'.read fvarId = state.read fvarId) ∧ state'.CellOut cell object

/-- The frame law of a call relation, with the runs from the state without the cell in
`call'`. -/
def CallFrameKeep (call call' : Name → List Value → State → State → Value → Prop) : Prop :=
  ∀ callee arguments, StepFrameKeep arguments (call callee arguments) (call' callee arguments)

/-- The frame laws of the let primitives other than calls. -/
structure Primitives.LetFrame (primitives : Primitives) : Prop where
  literal : ∀ literal, StepFrameKeep [] (primitives.literal literal) (primitives.literal literal)
  partialApply : ∀ name values,
    StepFrameKeep values (primitives.partialApply name values) (primitives.partialApply name values)
  applyClosure : ∀ closure values, StepFrameKeep (closure :: values)
    (primitives.applyClosure closure values) (primitives.applyClosure closure values)
  reset : ∀ fields object,
    StepFrameKeep [object] (primitives.reset fields object) (primitives.reset fields object)
  reuse : ∀ object info update values, StepFrameKeep (object :: values)
    (primitives.reuse object info update values) (primitives.reuse object info update values)
  box : ∀ type value, StepFrameKeep [value] (primitives.box type value) (primitives.box type value)
  unbox : ∀ type value,
    StepFrameKeep [value] (primitives.unbox type value) (primitives.unbox type value)

/-- The frame laws of the reference effects `dec` and `del`. -/
structure Primitives.ReferenceEffectFrame (primitives : Primitives) : Prop where
  decrement : ∀ value count persistent checked size, EffectFrameKeep [value]
    (primitives.decrement value count persistent checked size)
    (primitives.decrement value count persistent checked size)
  delete : ∀ value, EffectFrameKeep [value] (primitives.delete value) (primitives.delete value)

/-- The frame law of the runs inside a body gives the frame law of calls, for every call
relation whose runs from the state without the cell are in the same relation. -/
theorem CallFrameKeep.frameOut {call : Name → List Value → State → State → Value → Prop}
    (keep : CallFrameKeep call call) : CallFrameOut call := by
  intro callee arguments state state' result cell object lookup belowNext away edges synchronous run
  obtain ⟨erased', erasedRun, gone, nextLe, restored, _, _, _⟩ :=
    keep callee arguments state state' result cell object
      ⟨lookup, belowNext, edges, synchronous⟩ away run
  exact ⟨erased', erasedRun, gone, nextLe, restored⟩

/-- The state without the cell, with the object put back, is the state, for every state, cell and
object at the cell. -/
theorem State.eraseObject_restore {state : State} {cell : Address} {object : HeapObject}
    (lookup : state.heap cell = some object) :
    state = { state.eraseObject cell with
      heap := (state.eraseObject cell).heap.insert cell object } := by
  cases state with
  | mk locals heap next =>
      change heap cell = some object at lookup
      show State.mk locals heap next = State.mk locals ((heap.erase cell).insert cell object) next
      congr 1
      funext address
      by_cases same : address = cell
      · rw [same, Heap.insert_self, lookup]
      · rw [Heap.insert_other _ _ _ _ same, Heap.erase_other _ _ _ same]

/-- Allocating an object whose synchronous children `fields` are not `.heap cell` keeps the frame
law, for every object and children: it allocates at `next`, above the cell, and adds no edge to
the cell. -/
theorem allocate_frameKeep {target : HeapObject} {fields : List Value}
    (children : target.payload.synchronousChildren? = some fields) :
    StepFrameKeep fields (fun state state' result => state.allocate target = (state', result))
      (fun state state' result => state.allocate target = (state', result)) := by
  intro state state' result cell object out away run
  have other : cell ≠ state.next := Nat.ne_of_lt (out.belowNext cell object out.lookup)
  have resultEq : result = .heap state.next := (congrArg Prod.snd run).symm
  have stateEq : state' = (state.allocate target).1 := (congrArg Prod.fst run).symm
  subst resultEq
  subst stateEq
  refine ⟨((state.eraseObject cell).allocate target).1, rfl, ?_, ?_, ?_,
    fun _ => rfl, fun equal => other (Value.heap.inj equal).symm, ?_⟩
  · show (state.heap.erase cell).insert state.next target cell = none
    rw [Heap.insert_other _ _ _ _ other, Heap.erase_self]
  · exact Nat.le_succ state.next
  · show State.mk state.locals (state.heap.insert state.next target) (state.next + 1) =
      State.mk state.locals (((state.heap.erase cell).insert state.next target).insert cell object)
        (state.next + 1)
    congr 1
    funext address
    by_cases same : address = cell
    · rw [same, Heap.insert_self, Heap.insert_other _ _ _ _ other, out.lookup]
    · rw [Heap.insert_other _ _ _ _ same]
      by_cases fresh : address = state.next
      · rw [fresh, Heap.insert_self, Heap.insert_self]
      · rw [Heap.insert_other _ _ _ _ fresh, Heap.insert_other _ _ _ _ fresh,
          Heap.erase_other _ _ _ same]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · show state.heap.insert state.next target cell = some object
      rw [Heap.insert_other _ _ _ _ other]
      exact out.lookup
    · intro address found lookupA
      show address < state.next + 1
      change state.heap.insert state.next target address = some found at lookupA
      by_cases fresh : address = state.next
      · rw [fresh]
        exact Nat.lt_succ_self _
      · rw [Heap.insert_other _ _ _ _ fresh] at lookupA
        exact Nat.lt_succ_of_lt (out.belowNext address found lookupA)
    · rw [State.allocate_heapOwnedCountExcept state children
        (fun member => other (List.mem_singleton.mp member).symm) cell, out.edges,
        ownedAddressCount_eq_zero (fun member => away _ member rfl)]
    · intro holder found holderOther lookupA
      change state.heap.insert state.next target holder = some found at lookupA
      by_cases fresh : holder = state.next
      · rw [fresh, Heap.insert_self] at lookupA
        rw [← Option.some.inj lookupA]
        exact ⟨fields, children⟩
      · rw [Heap.insert_other _ _ _ _ fresh] at lookupA
        exact out.synchronous holder found holderOther lookupA

/-- Constructor allocation keeps the frame law, for every constructor and fields: a constructor
with no runtime field keeps the state, every other one is `allocate_frameKeep`. -/
theorem constructorAllocation_frameKeep (info : CtorInfo) (fields : List Value) :
    StepFrameKeep fields (ConstructorAllocation info fields) (ConstructorAllocation info fields) := by
  intro state state' result cell object out away run
  unfold ConstructorAllocation at run
  by_cases scalar : info.isScalar
  · rw [ite_eq_left scalar] at run
    obtain ⟨kept, rfl⟩ := run
    rw [kept]
    refine ⟨state.eraseObject cell, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ConstructorAllocation
      rw [ite_eq_left scalar]
      exact ⟨rfl, rfl⟩
    · exact Heap.erase_self _ _
    · exact Nat.le_refl _
    · exact State.eraseObject_restore out.lookup
    · exact fun _ => rfl
    · intro equal
      cases equal
    · exact out
  · rw [ite_eq_right scalar] at run
    obtain ⟨erased', run', rest⟩ :=
      allocate_frameKeep (target := HeapObject.initialConstructor info fields)
        (by simp [HeapObject.initialConstructor, Payload.synchronousChildren?])
        state state' result cell object out away run
    refine ⟨erased', ?_, rest⟩
    unfold ConstructorAllocation
    rw [ite_eq_right scalar]
    exact run'

/-- Object projection keeps the frame law, for every index and value: it reads an object other
than the cell, and the field it returns is not `.heap cell`, since no object other than the cell
has an edge to the cell. -/
theorem objectProjection_frameKeep (index : Nat) (value : Value) :
    StepFrameKeep [value] (ObjectProjection index value) (ObjectProjection index value) := by
  intro state state' result cell object out away run
  cases run with
  | @constructor found objectFields _ _ address _ usizeFields scalarBytes lookupA payloadA field =>
      have other : address ≠ cell := fun same =>
        away _ (List.mem_singleton.mpr rfl) (congrArg Value.heap same)
      have notCell : result ≠ .heap cell := by
        intro equal
        have positive := Source.Ownership.Invariant.heapOwnedCountExcept_pos_of_mem
          (cells := [cell]) (children := objectFields) out.belowNext
          (fun inCells => other (List.mem_singleton.mp inCells)) lookupA
          (by rw [payloadA]; rfl) (by rw [← equal]; exact List.mem_of_getElem? field)
        rw [out.edges] at positive
        exact Nat.lt_irrefl _ positive
      refine ⟨state.eraseObject cell, ?_, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, fun _ => rfl, notCell, out⟩
      have erasedLookup : (state.eraseObject cell).heap address = some found := by
        show state.heap.erase cell address = some found
        rw [Heap.erase_other _ _ _ other]
        exact lookupA
      exact ObjectProjection.constructor erasedLookup payloadA field

/-- Erasing the cell leaves every other address of the heap alone. -/
theorem State.eraseObject_heap_other {state : State} {cell address : Address}
    (other : address ≠ cell) : (state.eraseObject cell).heap address = state.heap address := by
  show state.heap.erase cell address = state.heap address
  exact Heap.erase_other _ _ _ other

/-- `isShared` keeps the frame law, for every value: it reads the header of an object other than
the cell and returns a scalar. -/
theorem isShared_frameKeep (value : Value) :
    StepFrameKeep [value] (IsShared value) (IsShared value) := by
  intro state state' result cell object out away run
  obtain ⟨address, rfl⟩ : ∃ address, value = .heap address := by
    cases run
    exact ⟨_, rfl⟩
  have other : address ≠ cell := fun same =>
    away _ (List.mem_singleton.mpr rfl) (congrArg Value.heap same)
  cases run with
  | heap lookupA =>
      refine ⟨state.eraseObject cell, ?_, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, fun _ => rfl, ?_, out⟩
      · exact IsShared.heap (by rw [State.eraseObject_heap_other other]; exact lookupA)
      · intro equal
        cases equal

/-- Machine-word projection keeps the frame law, for every index and value: it reads an object
other than the cell and returns a scalar. -/
theorem usizeProjection_frameKeep (index : Nat) (value : Value) :
    StepFrameKeep [value] (USizeProjection index value) (USizeProjection index value) := by
  intro state state' result cell object out away run
  obtain ⟨address, rfl⟩ : ∃ address, value = .heap address := by
    cases run
    exact ⟨_, rfl⟩
  have other : address ≠ cell := fun same =>
    away _ (List.mem_singleton.mpr rfl) (congrArg Value.heap same)
  cases run with
  | constructor lookupA payloadA indexA fieldA =>
      refine ⟨state.eraseObject cell, ?_, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, fun _ => rfl, ?_, out⟩
      · exact USizeProjection.constructor
          (by rw [State.eraseObject_heap_other other]; exact lookupA) payloadA indexA fieldA
      · intro equal
        cases equal

/-- Scalar projection keeps the frame law, for every byte order, word index, offset, type and
value: it reads an object other than the cell and returns a scalar. -/
theorem scalarProjection_frameKeep (byteOrder : ByteOrder) (wordIndex offset : Nat)
    (resultType : Expr) (value : Value) :
    StepFrameKeep [value] (ScalarProjection byteOrder wordIndex offset resultType value)
      (ScalarProjection byteOrder wordIndex offset resultType value) := by
  intro state state' result cell object out away run
  obtain ⟨address, rfl⟩ : ∃ address, value = .heap address := by
    cases run
    exact ⟨_, rfl⟩
  have other : address ≠ cell := fun same =>
    away _ (List.mem_singleton.mpr rfl) (congrArg Value.heap same)
  cases run with
  | constructor lookupA payloadA indexA typeA bytesA boundA sliceA =>
      refine ⟨state.eraseObject cell, ?_, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, fun _ => rfl, ?_, out⟩
      · exact ScalarProjection.constructor
          (by rw [State.eraseObject_heap_other other]; exact lookupA) payloadA indexA typeA bytesA
          boundA sliceA
      · intro equal
        cases equal

/-- `setTag` keeps the frame law, for every value and tag: it rewrites the header of an object
other than the cell and keeps its payload, so the edges stay. -/
theorem setTag_frameKeep (value : Value) (tag : Nat) :
    EffectFrameKeep [value] (SetTag value tag) (SetTag value tag) := by
  intro state state' cell object out away run
  obtain ⟨address, rfl⟩ : ∃ address, value = .heap address := by
    cases run
    exact ⟨_, rfl⟩
  have other : address ≠ cell := fun same =>
    away _ (List.mem_singleton.mpr rfl) (congrArg Value.heap same)
  have nextEq : state'.next = state.next := by
    cases run
    rfl
  have reads : ∀ fvarId, state'.read fvarId = state.read fvarId := by
    cases run
    intro _
    rfl
  have erasedRun : SetTag (.heap address) tag (state.eraseObject cell) (state'.eraseObject cell) := by
    cases run with
    | constructor lookupA payloadA =>
        rw [State.eraseObject_replaceObject_comm _ _ _ _ (Ne.symm other)]
        exact SetTag.constructor (by rw [State.eraseObject_heap_other other]; exact lookupA)
          payloadA
  have outFinal : state'.CellOut cell object := by
    cases run with
    | constructor lookupA payloadA =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · show state.heap.insert address _ cell = some object
          rw [Heap.insert_other _ _ _ _ (Ne.symm other)]
          exact out.lookup
        · intro holder found lookupH
          show holder < state.next
          change state.heap.insert address _ holder = some found at lookupH
          by_cases same : holder = address
          · rw [same]
            exact out.belowNext address _ lookupA
          · rw [Heap.insert_other _ _ _ _ same] at lookupH
            exact out.belowNext holder found lookupH
        · show (state.heap.insert address _).ownedCountUpToExcept [cell] state.next cell = 0
          rw [Heap.ownedCountUpToExcept_congr (heap := state.heap) (fun source => ?_) [cell]
            state.next]
          · exact out.edges
          · by_cases same : source = address
            · rw [same]
              unfold Heap.ownedContribution
              rw [Heap.insert_self, lookupA]
              rfl
            · unfold Heap.ownedContribution
              rw [Heap.insert_other _ _ _ _ same]
        · intro holder found holderOther lookupH
          change state.heap.insert address _ holder = some found at lookupH
          by_cases same : holder = address
          · rw [same, Heap.insert_self] at lookupH
            rw [← Option.some.inj lookupH]
            obtain ⟨children, synchronous⟩ := out.synchronous address _ other lookupA
            exact ⟨children, synchronous⟩
          · rw [Heap.insert_other _ _ _ _ same] at lookupH
            exact out.synchronous holder found holderOther lookupH
  exact ⟨state'.eraseObject cell, erasedRun, Heap.erase_self _ _, Nat.le_of_eq nextEq.symm,
    State.eraseObject_restore outFinal.lookup, reads, outFinal⟩

/-- Replacing an object other than the cell by one with synchronous children and no more edges to
the cell keeps `CellOut`, for every state, cell and replacement. -/
theorem State.CellOut.replaceObject {state : State} {cell address : Address}
    {object found replacement : HeapObject} (out : state.CellOut cell object)
    (other : address ≠ cell) (lookupA : state.heap address = some found)
    (synchronous : ∃ children, replacement.payload.synchronousChildren? = some children)
    (noMore : replacement.synchronousOwnedCount cell ≤ found.synchronousOwnedCount cell) :
    (state.replaceObject address replacement).CellOut cell object := by
  have foundEdge : found.synchronousOwnedCount cell = 0 := by
    have bound := Heap.ownedContribution_le_ownedCountUpToExcept state.heap (cells := [cell]) cell
      (out.belowNext address found lookupA) (fun inCells => other (List.mem_singleton.mp inCells))
    have edges : state.heap.ownedCountUpToExcept [cell] state.next cell = 0 := out.edges
    have contribution : state.heap.ownedContribution address cell = found.synchronousOwnedCount cell := by
      unfold Heap.ownedContribution
      rw [lookupA]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · show state.heap.insert address replacement cell = some object
    rw [Heap.insert_other _ _ _ _ (Ne.symm other)]
    exact out.lookup
  · intro holder found' lookupH
    show holder < state.next
    change state.heap.insert address replacement holder = some found' at lookupH
    by_cases same : holder = address
    · rw [same]
      exact out.belowNext address found lookupA
    · rw [Heap.insert_other _ _ _ _ same] at lookupH
      exact out.belowNext holder found' lookupH
  · show (state.heap.insert address replacement).ownedCountUpToExcept [cell] state.next cell = 0
    rw [Heap.ownedCountUpToExcept_congr (heap := state.heap) (fun source => ?_) [cell] state.next]
    · exact out.edges
    · by_cases same : source = address
      · have newEdge : replacement.synchronousOwnedCount cell = 0 := by omega
        rw [same]
        unfold Heap.ownedContribution
        rw [Heap.insert_self, lookupA]
        exact newEdge.trans foundEdge.symm
      · unfold Heap.ownedContribution
        rw [Heap.insert_other _ _ _ _ same]
  · intro holder found' holderOther lookupH
    change state.heap.insert address replacement holder = some found' at lookupH
    by_cases same : holder = address
    · rw [same, Heap.insert_self] at lookupH
      rw [← Option.some.inj lookupH]
      exact synchronous
    · rw [Heap.insert_other _ _ _ _ same] at lookupH
      exact out.synchronous holder found' holderOther lookupH

/-- An effect that replaces an object other than the cell keeps the frame law, once its run from
the state without the cell is the same replacement there. -/
theorem State.CellOut.replaceObject_frame {state : State} {cell address : Address}
    {object found replacement : HeapObject} {step' : State → State → Prop}
    (out : state.CellOut cell object) (other : address ≠ cell)
    (lookupA : state.heap address = some found)
    (synchronous : ∃ children, replacement.payload.synchronousChildren? = some children)
    (noMore : replacement.synchronousOwnedCount cell ≤ found.synchronousOwnedCount cell)
    (run' : step' (state.eraseObject cell) ((state.eraseObject cell).replaceObject address replacement)) :
    ∃ erased', step' (state.eraseObject cell) erased' ∧ erased'.heap cell = none ∧
      state.next ≤ erased'.next ∧
      state.replaceObject address replacement = { erased' with heap := erased'.heap.insert cell object } ∧
      (∀ fvarId, (state.replaceObject address replacement).read fvarId = state.read fvarId) ∧
      (state.replaceObject address replacement).CellOut cell object := by
  have outFinal := out.replaceObject other lookupA synchronous noMore
  refine ⟨(state.replaceObject address replacement).eraseObject cell, ?_, Heap.erase_self _ _,
    Nat.le_refl _, State.eraseObject_restore outFinal.lookup, fun _ => rfl, outFinal⟩
  rw [State.eraseObject_replaceObject_comm _ _ _ _ (Ne.symm other)]
  exact run'

/-- Machine-word field writes keep the frame law, for every object, index and value. -/
theorem usizeSet_frameKeep (target : Value) (index : Nat) (value : Value) :
    EffectFrameKeep [target, value] (USizeSet target index value) (USizeSet target index value) := by
  intro state state' cell object out away run
  obtain ⟨address, rfl⟩ : ∃ address, target = .heap address := by
    cases run
    exact ⟨_, rfl⟩
  have other : address ≠ cell := fun same =>
    away _ (List.mem_cons_self ..) (congrArg Value.heap same)
  cases run with
  | constructor lookupA payloadA baseA indexA =>
      exact out.replaceObject_frame other lookupA
        (by simp [HeapObject.withUSizeField, payloadA, Payload.synchronousChildren?])
        (by simp [HeapObject.withUSizeField, HeapObject.synchronousOwnedCount, payloadA,
          Payload.synchronousChildren?])
        (USizeSet.constructor (by rw [State.eraseObject_heap_other other]; exact lookupA) payloadA
          baseA indexA)

/-- Scalar field writes keep the frame law, for every byte order, object, word index, offset, value
and type. -/
theorem scalarSet_frameKeep (byteOrder : ByteOrder) (target : Value) (wordIndex offset : Nat)
    (value : Value) (type : Expr) :
    EffectFrameKeep [target, value] (ScalarSet byteOrder target wordIndex offset value type)
      (ScalarSet byteOrder target wordIndex offset value type) := by
  intro state state' cell object out away run
  obtain ⟨address, rfl⟩ : ∃ address, target = .heap address := by
    cases run
    exact ⟨_, rfl⟩
  have other : address ≠ cell := fun same =>
    away _ (List.mem_cons_self ..) (congrArg Value.heap same)
  cases run with
  | constructor lookupA payloadA indexA typeA bytesA boundA =>
      exact out.replaceObject_frame other lookupA
        (by simp [HeapObject.withScalarBytes, payloadA, Payload.synchronousChildren?])
        (by simp [HeapObject.withScalarBytes, HeapObject.synchronousOwnedCount, payloadA,
          Payload.synchronousChildren?])
        (ScalarSet.constructor (by rw [State.eraseObject_heap_other other]; exact lookupA) payloadA
          indexA typeA bytesA boundA)

/-- Object field writes keep the frame law, for every object, index and value: the written value
is not `.heap cell`, and no other field was. -/
theorem objectSet_frameKeep (target : Value) (index : Nat) (value : Value) :
    EffectFrameKeep [target, value] (ObjectSet target index value) (ObjectSet target index value) := by
  intro state state' cell object out away run
  obtain ⟨address, rfl⟩ : ∃ address, target = .heap address := by
    cases run
    exact ⟨_, rfl⟩
  have other : address ≠ cell := fun same =>
    away _ (List.mem_cons_self ..) (congrArg Value.heap same)
  have valueAway : value ≠ .heap cell := away _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))
  cases run with
  | constructor lookupA payloadA indexA valueA =>
      refine out.replaceObject_frame other lookupA
        (by simp [HeapObject.withObjectField, payloadA, Payload.synchronousChildren?]) ?_
        (ObjectSet.constructor (by rw [State.eraseObject_heap_other other]; exact lookupA) payloadA
          indexA valueA)
      simp only [HeapObject.withObjectField, HeapObject.synchronousOwnedCount, payloadA,
        Payload.synchronousChildren?]
      refine Nat.le_trans (Nat.le_of_eq (ownedAddressCount_eq_zero ?_)) (Nat.zero_le _)
      intro member
      rcases List.mem_or_eq_of_mem_set member with inFields | equal
      · have positive := Source.Ownership.Invariant.heapOwnedCountExcept_pos_of_mem
          (cells := [cell]) out.belowNext (fun inCells => other (List.mem_singleton.mp inCells))
          lookupA (by rw [payloadA]; rfl) inFields
        rw [out.edges] at positive
        exact Nat.lt_irrefl _ positive
      · exact valueAway equal.symm

/-- Increments keep the frame law, for every value, count and flags: a heap increment rewrites the
header of an object other than the cell. -/
theorem increment_frameKeep (value : Value) (count : Nat) (check persistent : Bool) :
    EffectFrameKeep [value] (Increment value count check persistent)
      (Increment value count check persistent) := by
  intro state state' cell object out away run
  have valueAway : value ≠ .heap cell := away _ (List.mem_singleton.mpr rfl)
  cases run with
  | persistent =>
      exact ⟨state.eraseObject cell, .persistent _ _ _ _, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, fun _ => rfl, out⟩
  | taggedChecked =>
      exact ⟨state.eraseObject cell, .taggedChecked _ _ _, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, fun _ => rfl, out⟩
  | heap lookupA =>
      exact out.replaceObject_frame (by intro same; exact valueAway (congrArg Value.heap same))
        lookupA (by
          obtain ⟨children, synchronous⟩ := out.synchronous _ _
            (by intro same; exact valueAway (congrArg Value.heap same)) lookupA
          exact ⟨children, synchronous⟩)
        (Nat.le_refl _)
        (.heap (by
          rw [State.eraseObject_heap_other (by intro same; exact valueAway (congrArg Value.heap same))]
          exact lookupA))

/-- The case tag of a value other than `.heap cell` is the same without the cell, for every state. -/
theorem Value.caseTag?_eraseObject {value : Value} {state : State} {cell : Address}
    (away : value ≠ .heap cell) :
    Value.caseTag? value (state.eraseObject cell) = Value.caseTag? value state := by
  cases value with
  | heap address =>
      have other : address ≠ cell := fun same => away (congrArg Value.heap same)
      show ((state.eraseObject cell).heap address).map (·.header.tag) =
        (state.heap address).map (·.header.tag)
      rw [State.eraseObject_heap_other other]
  | tagged => rfl
  | scalar => rfl

/-- Writing a local keeps `CellOut`, for every local and value. -/
theorem State.CellOut.write {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object) (fvarId : FVarId) (value : Value) :
    (state.write fvarId value).CellOut cell object :=
  ⟨out.lookup, out.belowNext, out.edges, out.synchronous⟩

/-- Erasing the cell commutes with writing a local, for every state, cell, local and value. -/
theorem State.eraseObject_write (state : State) (cell : Address) (fvarId : FVarId)
    (value : Value) :
    (state.write fvarId value).eraseObject cell = (state.eraseObject cell).write fvarId value :=
  rfl

/-- Argument evaluation reads locals only: it gives the same values without the cell, and no value
is `.heap cell` when no local is, for every call relations, state and arguments. -/
theorem EvalArgs.eraseObject {primitives : Primitives}
    {call call' : Name → List Value → State → State → Value → Prop} {state : State}
    {cell : Address} {args : List (Arg .impure)}
    {values : List (Source.withCall (model primitives) call).Value}
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    (run : EvalArgs (Source.withCall (model primitives) call) state args values) :
    EvalArgs (Source.withCall (model primitives) call') (state.eraseObject cell) args values ∧
      ∀ value ∈ values, value ≠ Value.heap cell := by
  induction run with
  | nil => exact ⟨.nil, fun _ member => nomatch member⟩
  | cons arg _ ih =>
      obtain ⟨rest, away⟩ := ih
      cases arg with
      | erased =>
          refine ⟨.cons .erased rest, ?_⟩
          intro value member equal
          rcases List.mem_cons.mp member with same | member
          · have bad : (Source.withCall (model primitives) call).erased = .heap cell :=
              same.symm.trans equal
            cases bad
          · exact away value member equal
      | fvar read =>
          refine ⟨.cons (.fvar read) rest, ?_⟩
          intro value member equal
          rcases List.mem_cons.mp member with same | member
          · exact locals _ (read.trans (congrArg some (same.symm.trans equal)))
          · exact away value member equal

/-- The let step keeps the frame law, for every call relations whose calls keep it and every
primitives whose let primitives keep it: its run from the state without the cell gives the same
result, and the result is not `.heap cell`. -/
theorem EvalLet.frameKeep {primitives : Primitives}
    {call call' : Name → List Value → State → State → Value → Prop}
    (lets : primitives.LetFrame) (calls : CallFrameKeep call call')
    {state state' : (Source.withCall (model primitives) call).State} {type : Expr}
    {value : LetValue .impure} {result : (Source.withCall (model primitives) call).Value}
    {cell : Address} {object : HeapObject}
    (run : EvalLet (Source.withCall (model primitives) call) state type value state' result)
    (out : State.CellOut state cell object)
    (locals : ∀ fvarId, State.read state fvarId ≠ some (Value.heap cell)) :
    ∃ erased' : State, EvalLet (Source.withCall (model primitives) call') (State.eraseObject state cell)
        type value erased' result ∧ erased'.heap cell = none ∧ State.next state ≤ erased'.next ∧
      state' = ({ erased' with heap := erased'.heap.insert cell object } : State) ∧
      (∀ fvarId, State.read state' fvarId = State.read state fvarId) ∧ result ≠ Value.heap cell ∧
      State.CellOut state' cell object := by
  have single : ∀ {fvarId : FVarId} {found : Value}, State.read state fvarId = some found →
      ∀ candidate ∈ [found], candidate ≠ Value.heap cell := fun read candidate member equal =>
    locals _ (read.trans (congrArg some ((List.mem_singleton.mp member).symm.trans equal)))
  cases run with
  | literal step =>
      obtain ⟨erased', run', rest⟩ :=
        lets.literal _ _ _ _ _ _ out (fun _ member => nomatch member) step
      exact ⟨erased', .literal run', rest⟩
  | erased =>
      refine ⟨State.eraseObject state cell, .erased, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, fun _ => rfl, ?_, out⟩
      intro equal
      cases equal
  | closureApply read argsRun step =>
      obtain ⟨argsErased, argsAway⟩ := EvalArgs.eraseObject (call' := call') locals argsRun
      obtain ⟨erased', run', rest⟩ := lets.applyClosure _ _ _ _ _ _ _ out (by
          intro candidate member
          rcases List.mem_cons.mp member with same | member
          · exact single read candidate (List.mem_singleton.mpr same)
          · exact argsAway candidate member) step
      exact ⟨erased', .closureApply read argsErased run', rest⟩
  | constructor argsRun step =>
      obtain ⟨argsErased, argsAway⟩ := EvalArgs.eraseObject (call' := call') locals argsRun
      obtain ⟨erased', run', rest⟩ :=
        constructorAllocation_frameKeep _ _ _ _ _ _ _ out argsAway step
      exact ⟨erased', .constructor argsErased run', rest⟩
  | objectProjection read step =>
      obtain ⟨erased', run', rest⟩ := objectProjection_frameKeep _ _ _ _ _ _ _ out (single read) step
      exact ⟨erased', .objectProjection read run', rest⟩
  | usizeProjection read step =>
      obtain ⟨erased', run', rest⟩ := usizeProjection_frameKeep _ _ _ _ _ _ _ out (single read) step
      exact ⟨erased', .usizeProjection read run', rest⟩
  | scalarProjection read step =>
      obtain ⟨erased', run', rest⟩ :=
        scalarProjection_frameKeep _ _ _ _ _ _ _ _ _ _ out (single read) step
      exact ⟨erased', .scalarProjection read run', rest⟩
  | fullApply argsRun step =>
      obtain ⟨argsErased, argsAway⟩ := EvalArgs.eraseObject (call' := call') locals argsRun
      obtain ⟨erased', run', rest⟩ := calls _ _ _ _ _ _ _ out argsAway step
      exact ⟨erased', .fullApply argsErased run', rest⟩
  | partialApply argsRun step =>
      obtain ⟨argsErased, argsAway⟩ := EvalArgs.eraseObject (call' := call') locals argsRun
      obtain ⟨erased', run', rest⟩ := lets.partialApply _ _ _ _ _ _ _ out argsAway step
      exact ⟨erased', .partialApply argsErased run', rest⟩
  | reset read step =>
      obtain ⟨erased', run', rest⟩ := lets.reset _ _ _ _ _ _ _ out (single read) step
      exact ⟨erased', .reset read run', rest⟩
  | reuse read argsRun step =>
      obtain ⟨argsErased, argsAway⟩ := EvalArgs.eraseObject (call' := call') locals argsRun
      obtain ⟨erased', run', rest⟩ := lets.reuse _ _ _ _ _ _ _ _ _ out (by
          intro candidate member
          rcases List.mem_cons.mp member with same | member
          · exact single read candidate (List.mem_singleton.mpr same)
          · exact argsAway candidate member) step
      exact ⟨erased', .reuse read argsErased run', rest⟩
  | box read step =>
      obtain ⟨erased', run', rest⟩ := lets.box _ _ _ _ _ _ _ out (single read) step
      exact ⟨erased', .box read run', rest⟩
  | unbox read step =>
      obtain ⟨erased', run', rest⟩ := lets.unbox _ _ _ _ _ _ _ out (single read) step
      exact ⟨erased', .unbox read run', rest⟩
  | isShared read step =>
      obtain ⟨erased', run', rest⟩ := isShared_frameKeep _ _ _ _ _ _ out (single read) step
      exact ⟨erased', .isShared read run', rest⟩

/-- Putting the object back at a free cell and erasing it again gives the state, for every state
whose heap has no object at the cell. -/
theorem State.eraseObject_insert_of_none {erased : State} {cell : Address} {object : HeapObject}
    (gone : erased.heap cell = none) :
    State.eraseObject ({ erased with heap := erased.heap.insert cell object } : State) cell =
      erased := by
  cases erased with
  | mk locals heap next =>
      change heap cell = none at gone
      show State.mk locals ((heap.insert cell object).erase cell) next = State.mk locals heap next
      congr 1
      funext address
      by_cases same : address = cell
      · rw [same, Heap.erase_self, gone]
      · rw [Heap.erase_other _ _ _ same, Heap.insert_other _ _ _ _ same]

/-- Writing a value other than `.heap cell` keeps every local away from the cell, for every state,
local and value. -/
theorem State.write_away {state : State} {cell : Address} {fvarId : FVarId} {value : Value}
    (locals : ∀ candidate, state.read candidate ≠ some (.heap cell)) (away : value ≠ .heap cell) :
    ∀ candidate, (state.write fvarId value).read candidate ≠ some (.heap cell) := by
  intro candidate
  unfold State.write State.read
  dsimp only
  split
  · intro equal
    exact away (Option.some.inj equal)
  · exact locals candidate

/-- Binding parameters keeps `CellOut` and keeps every local away from the cell when no value is
`.heap cell`, and it binds the same values without the cell, for every call relations, parameters,
values and state. -/
theorem bindParams_frameKeep {primitives : Primitives}
    {call call' : Name → List Value → State → State → Value → Prop} {cell : Address}
    {object : HeapObject} :
    ∀ (params : List (Param .impure)) (values : List (Source.withCall (model primitives) call).Value)
      (state state' : (Source.withCall (model primitives) call).State),
      State.CellOut state cell object →
      (∀ fvarId, State.read state fvarId ≠ some (Value.heap cell)) →
      (∀ value ∈ values, value ≠ Value.heap cell) →
      bindParams (Source.withCall (model primitives) call) params values state = some state' →
      bindParams (Source.withCall (model primitives) call') params values (State.eraseObject state cell) =
          some (State.eraseObject state' cell) ∧
        State.CellOut state' cell object ∧ (∀ fvarId, State.read state' fvarId ≠ some (Value.heap cell))
  | [], [], state, state', out, locals, _, bound => by
      simp only [bindParams, Option.some.injEq] at bound
      subst bound
      exact ⟨rfl, out, locals⟩
  | param :: params, value :: values, state, state', out, locals, away, bound => by
      simp only [bindParams] at bound ⊢
      exact bindParams_frameKeep params values (State.write state param.fvarId value) state'
        (out.write param.fvarId value)
        (State.write_away locals (away value (List.mem_cons.mpr (Or.inl rfl))))
        (fun other mem => away other (List.mem_cons.mpr (Or.inr mem))) bound
  | [], _ :: _, _, _, _, _, _, bound => by simp [bindParams] at bound
  | _ :: _, [], _, _, _, _, _, bound => by simp [bindParams] at bound

/-- A local's value is not `.heap cell` when no local is, for every state. -/
theorem State.read_away {state : State} {cell : Address} {fvarId : FVarId} {value : Value}
    (locals : ∀ candidate, state.read candidate ≠ some (.heap cell))
    (read : state.read fvarId = some value) : value ≠ .heap cell := by
  intro equal
  subst equal
  exact locals _ read

/-- A one-element list of values none of which is `.heap cell`. -/
theorem away_one {cell : Address} {first : Value} (away : first ≠ .heap cell) :
    ∀ value ∈ [first], value ≠ Value.heap cell := by
  intro value member
  rcases List.mem_cons.mp member with rfl | member
  · exact away
  · nomatch member

/-- A two-element list of values none of which is `.heap cell`. -/
theorem away_pair {cell : Address} {first second : Value} (away : first ≠ .heap cell)
    (away' : second ≠ .heap cell) : ∀ value ∈ [first, second], value ≠ Value.heap cell := by
  intro value member
  rcases List.mem_cons.mp member with rfl | member
  · exact away
  · exact away_one away' value member

/-- One argument evaluates the same without the cell, and its value is not `.heap cell`. -/
theorem EvalArg.eraseObject {primitives : Primitives}
    {call call' : Name → List Value → State → State → Value → Prop} {state : State}
    {cell : Address} {arg : Arg .impure} {value : (Source.withCall (model primitives) call).Value}
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    (run : EvalArg (Source.withCall (model primitives) call) state arg value) :
    EvalArg (Source.withCall (model primitives) call') (state.eraseObject cell) arg value ∧
      value ≠ Value.heap cell := by
  cases run with
  | erased =>
      refine ⟨.erased, ?_⟩
      intro equal
      have bad : (Source.withCall (model primitives) call).erased = .heap cell := equal
      cases bad
  | fvar read =>
      exact ⟨.fvar read, fun equal => locals _ (read.trans (congrArg some equal))⟩

/-- Binding parameters keeps `next`. -/
theorem bindParams_next {primitives : Primitives}
    {call : Name → List Value → State → State → Value → Prop} :
    ∀ (params : List (Param .impure)) (values : List (Source.withCall (model primitives) call).Value)
      (state state' : (Source.withCall (model primitives) call).State),
      bindParams (Source.withCall (model primitives) call) params values state = some state' →
      State.next state' = State.next state
  | [], [], state, state', bound => by
      simp only [bindParams, Option.some.injEq] at bound
      subst bound
      rfl
  | param :: params, value :: values, state, state', bound => by
      simp only [bindParams] at bound
      have inner := bindParams_next params values _ state' bound
      exact inner
  | [], _ :: _, _, _, bound => by simp [bindParams] at bound
  | _ :: _, [], _, _, bound => by simp [bindParams] at bound

/-- A run from the state without the cell after a write is a run from the written state without
the cell, for every state whose heap has no object at the cell. -/
theorem Exec.eraseObject_write_restore {primitives : Primitives}
    {call' : Name → List Value → State → State → Value → Prop} {joins : JoinEnv}
    {code : Code .impure} {erased : State} {cell : Address} {object : HeapObject}
    {fvarId : FVarId} {value : Value}
    {outcome : ExecResult (Source.withCall (model primitives) call')}
    (gone : erased.heap cell = none)
    (run : Exec (Source.withCall (model primitives) call') joins
      (State.eraseObject (State.write ({ erased with heap := erased.heap.insert cell object } : State)
        fvarId value) cell) code outcome) :
    Exec (Source.withCall (model primitives) call') joins (State.write erased fvarId value) code
      outcome := by
  rw [State.eraseObject_write, State.eraseObject_insert_of_none gone] at run
  exact run

/-- The frame law of the returning runs, for every program, state, cell and call relations whose
calls keep the frame law and every primitives whose primitives keep it. -/
theorem Exec.frameKeep {primitives : Primitives}
    {call call' : Name → List Value → State → State → Value → Prop}
    (lets : primitives.LetFrame) (refs : primitives.ReferenceEffectFrame)
    (calls : CallFrameKeep call call') {cell : Address} {object : HeapObject}
    {joins : JoinEnv} {state : (Source.withCall (model primitives) call).State}
    {code : Code .impure} {outcome : ExecResult (Source.withCall (model primitives) call)}
    (run : Exec (Source.withCall (model primitives) call) joins state code outcome) :
    ∀ {result : (Source.withCall (model primitives) call).Value}
      {final : (Source.withCall (model primitives) call).State},
      outcome = .returned result final →
      State.CellOut state cell object →
      (∀ fvarId, State.read state fvarId ≠ some (Value.heap cell)) →
      ∃ erased' : State, Exec (Source.withCall (model primitives) call') joins
          (State.eraseObject state cell) code (.returned result erased') ∧
        erased'.heap cell = none ∧ State.next state ≤ erased'.next ∧
        final = ({ erased' with heap := erased'.heap.insert cell object } : State) ∧
        result ≠ Value.heap cell ∧ State.CellOut final cell object := by
  induction run with
  | letStep hvalue hnext ih =>
      intro result final same out locals
      obtain ⟨erased', run', gone, below, hstate, reads, away, out'⟩ :=
        EvalLet.frameKeep lets calls hvalue out locals
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same (out'.write _ _)
          (State.write_away (fun fvarId => by rw [reads]; exact locals fvarId) away)
      exact ⟨erased'', .letStep run' (Exec.eraseObject_write_restore gone run''), gone'',
        Nat.le_trans below below'', rest⟩
  | joinPoint hnext ih =>
      intro result final same out locals
      obtain ⟨erased', run', rest⟩ := ih same out locals
      exact ⟨erased', .joinPoint run', rest⟩
  | jump hjoin hargs hbind hbody ih =>
      intro result final same out locals
      obtain ⟨args', away⟩ := EvalArgs.eraseObject (call' := call') locals hargs
      obtain ⟨bind', out', locals'⟩ :=
        bindParams_frameKeep (call' := call') _ _ _ _ out locals away hbind
      obtain ⟨erased', run', gone, below, rest⟩ := ih same out' locals'
      exact ⟨erased', .jump hjoin args' bind' run', gone,
        Nat.le_trans (Nat.le_of_eq (bindParams_next _ _ _ _ hbind).symm) below, rest⟩
  | cases hdiscr htag hselect hbody ih =>
      intro result final same out locals
      obtain ⟨erased', run', rest⟩ := ih same out locals
      exact ⟨erased', .cases hdiscr
        ((Value.readTag?_congr (Value.caseTag?_eraseObject (State.read_away locals hdiscr)) _).trans
          htag) hselect run', rest⟩
  | «return» hvalue =>
      intro result final same out locals
      cases same
      exact ⟨_, .return hvalue, Heap.erase_self _ _, Nat.le_refl _,
        State.eraseObject_restore out.lookup, State.read_away locals hvalue, out⟩
  | unreachable =>
      intro result final same
      cases same
  | objectSet hobject hvalue hset hnext ih =>
      intro result final same out locals
      obtain ⟨arg', valueAway⟩ := EvalArg.eraseObject (call' := call') locals hvalue
      obtain ⟨erased', set', gone, below, hstate, reads, out'⟩ :=
        objectSet_frameKeep _ _ _ _ _ _ _ out
          (away_pair (State.read_away locals hobject) valueAway) hset
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same out' (fun fvarId => by rw [reads]; exact locals fvarId)
      rw [State.eraseObject_insert_of_none gone] at run''
      exact ⟨erased'', .objectSet hobject arg' set' run'', gone'', Nat.le_trans below below'', rest⟩
  | usizeSet hobject hvalue hset hnext ih =>
      intro result final same out locals
      obtain ⟨erased', set', gone, below, hstate, reads, out'⟩ :=
        usizeSet_frameKeep _ _ _ _ _ _ _ out
          (away_pair (State.read_away locals hobject) (State.read_away locals hvalue)) hset
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same out' (fun fvarId => by rw [reads]; exact locals fvarId)
      rw [State.eraseObject_insert_of_none gone] at run''
      exact ⟨erased'', .usizeSet hobject hvalue set' run'', gone'', Nat.le_trans below below'', rest⟩
  | scalarSet hobject hvalue hset hnext ih =>
      intro result final same out locals
      obtain ⟨erased', set', gone, below, hstate, reads, out'⟩ :=
        scalarSet_frameKeep _ _ _ _ _ _ _ _ _ _ out
          (away_pair (State.read_away locals hobject) (State.read_away locals hvalue)) hset
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same out' (fun fvarId => by rw [reads]; exact locals fvarId)
      rw [State.eraseObject_insert_of_none gone] at run''
      exact ⟨erased'', .scalarSet hobject hvalue set' run'', gone'', Nat.le_trans below below'', rest⟩
  | setTag hobject hset hnext ih =>
      intro result final same out locals
      obtain ⟨erased', set', gone, below, hstate, reads, out'⟩ :=
        setTag_frameKeep _ _ _ _ _ _ out (away_one (State.read_away locals hobject)) hset
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same out' (fun fvarId => by rw [reads]; exact locals fvarId)
      rw [State.eraseObject_insert_of_none gone] at run''
      exact ⟨erased'', .setTag hobject set' run'', gone'', Nat.le_trans below below'', rest⟩
  | increment hvalue hinc hnext ih =>
      intro result final same out locals
      obtain ⟨erased', inc', gone, below, hstate, reads, out'⟩ :=
        increment_frameKeep _ _ _ _ _ _ _ _ out (away_one (State.read_away locals hvalue)) hinc
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same out' (fun fvarId => by rw [reads]; exact locals fvarId)
      rw [State.eraseObject_insert_of_none gone] at run''
      exact ⟨erased'', .increment hvalue inc' run'', gone'', Nat.le_trans below below'', rest⟩
  | decrement hvalue hdec hnext ih =>
      intro result final same out locals
      obtain ⟨erased', dec', gone, below, hstate, reads, out'⟩ :=
        refs.decrement _ _ _ _ _ _ _ _ _ out (away_one (State.read_away locals hvalue)) hdec
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same out' (fun fvarId => by rw [reads]; exact locals fvarId)
      rw [State.eraseObject_insert_of_none gone] at run''
      exact ⟨erased'', .decrement hvalue dec' run'', gone'', Nat.le_trans below below'', rest⟩
  | delete hvalue hdelete hnext ih =>
      intro result final same out locals
      obtain ⟨erased', delete', gone, below, hstate, reads, out'⟩ :=
        refs.delete _ _ _ _ _ out (away_one (State.read_away locals hvalue)) hdelete
      subst hstate
      obtain ⟨erased'', run'', gone'', below'', rest⟩ :=
        ih same out' (fun fvarId => by rw [reads]; exact locals fvarId)
      rw [State.eraseObject_insert_of_none gone] at run''
      exact ⟨erased'', .delete hvalue delete' run'', gone'', Nat.le_trans below below'', rest⟩

/-- The closed calls keep the frame law, for every program and every primitives whose
primitives and calls keep it. -/
theorem closedCall_frameKeep {P : List (Decl .impure)} {primitives : Primitives}
    (lets : primitives.LetFrame) (refs : primitives.ReferenceEffectFrame)
    (calls : CallFrameKeep primitives.call primitives.call) :
    CallFrameKeep
      (Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
        Source.Model.leave)
      (Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) := by
  intro callee arguments state state' result cell object out away run
  refine (run (fun f vs s s' r =>
      Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave f vs s s' r ∧
        ∀ (cell : Address) (object : HeapObject), State.CellOut s cell object →
          (∀ value ∈ vs, value ≠ Value.heap cell) →
          ∃ erased' : State, Source.closedCall (rt := model primitives) P primitives.call
              Source.Model.enter Source.Model.leave f vs (State.eraseObject s cell) erased' r ∧
            erased'.heap cell = none ∧ State.next s ≤ erased'.next ∧
            s' = ({ erased' with heap := erased'.heap.insert cell object } : State) ∧
            (∀ fvarId, State.read s' fvarId = State.read s fvarId) ∧ r ≠ Value.heap cell ∧
            State.CellOut s' cell object) ?_ ?_).2 cell object out away
  · intro f vs s s' r step
    refine ⟨Source.closedCall_prim step, ?_⟩
    intro cell object out away
    obtain ⟨erased', step', rest⟩ := calls f vs s s' r cell object out away step
    exact ⟨erased', Source.closedCall_prim step', rest⟩
  · intro d mem body value vs s s₀ r s₁ bound exec
    have mono := Source.exec_mono
      (c := by
        exact Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave)
      (by intro _ _ _ _ _ step; exact step.1) exec
    refine ⟨Source.closedCall_body mem value bound mono, ?_⟩
    intro cell object out away
    have outEnter : State.CellOut (Source.Model.enter s) cell object :=
      ⟨out.lookup, out.belowNext, out.edges, out.synchronous⟩
    have localsEnter : ∀ fvarId, State.read (Source.Model.enter s) fvarId ≠ some (Value.heap cell) := by
      intro fvarId equal
      exact nomatch (equal : (none : Option Value) = some (Value.heap cell))
    obtain ⟨bind', out₀, locals₀⟩ :=
      bindParams_frameKeep _ _ _ _ outEnter localsEnter away
        ((Source.bindParams_withCall _ _ _ _).trans bound)
    obtain ⟨erased', run', gone, below, hfinal, away', out'⟩ :=
      Exec.frameKeep (call' := (Source.closedCall (rt := model primitives) P primitives.call Source.Model.enter
          Source.Model.leave)) lets refs
        (fun _ _ _ _ _ _ _ out away step => step.2 _ _ out away) exec rfl
        out₀ locals₀
    subst hfinal
    refine ⟨Source.Model.leave (State.eraseObject s cell) erased',
      Source.closedCall_body mem value ((Source.bindParams_withCall _ _ _ _).symm.trans bind') run',
      gone, ?_, rfl, fun _ => rfl, away', ⟨out'.lookup, out'.belowNext, out'.edges, out'.synchronous⟩⟩
    exact Nat.le_trans (Nat.le_of_eq (bindParams_next _ _ _ _
      ((Source.bindParams_withCall _ _ _ _).trans bound)).symm) below

end CertiLean.Runtime
