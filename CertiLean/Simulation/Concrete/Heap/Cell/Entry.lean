/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Call.Images
public import CertiLean.Simulation.Concrete.Heap.Covered.Image

/-!
# The compact state of the fast arm is at `Entry`

At the fast arm of a reset block the reuse cell is held apart (`ResetCellFact`): the heap edges
of the cell are not counted and its fields may be absent. A call there runs from the state
without the cell (`ResetCellFact.eraseCell`), and its C run is read off the compact state, where
the addresses above the cell move one down (`State.compactCell`). This file proves that the
compact state has every fact a covered call needs, for every state, cell and list of owned
values:

* `Value.ownedAddressCount_rename_compactAddress`, `ownedAddressCount_map_compactAddress`: the
  owned occurrences of an address in renamed values other than `.heap cell` are those of
  `skipAddress cell` of it.
* `Heap.ownedContribution_compactCell`, `Heap.ownedCountUpTo_compactCell`,
  `State.compactCell_heapOwnedCount`: the heap edges to an address of the compact state are the
  heap edges to `skipAddress cell` of it, when the cell is absent and no child is `.heap cell`.
* `ChildrenPresent.child_ne`, `ChildrenPresent.compactCell`, `Entry.compactCell`,
  `State.CascadeHeap.compactCell`, `CountsFit.compactCell`: the state without the cell keeps
  `ChildrenPresent`, `Entry` (for the renamed tokens), the cascade heap and the room of the counts
  in its compact state.
* `State.KindHeap.compactCell`: the compact state keeps `State.KindHeap kind` at every `kind` that
  renaming keeps (`Payload.Constructor.rename`); `State.CascadeHeap.compactCell` is its instance.
* `GeneratedValueType.rename`, `ParametersTyped.rename`: renamed arguments keep their generated
  types.
* `ResetCellFact.toFrame`: the fast-arm fact with owned locals is the fast-arm fact with their
  values in front of the frame and no owned local.
* `ResetCellFact.cellOut`: the fast-arm fact gives `CellOut` for the reuse cell.
* `CoveredCallRuns.runImages`: every call beside the reuse cell of the fast arm, with no argument
  `.heap cell`, at three levels of its images (`CallImages`), is a counted C run of the callee,
  for every set of covered calls (`CoveredCallRuns`).
* `CoveredCallRuns.runAround`: so is every closed call over the modeled externs, for every set
  of covered closed calls (`CoveredCallRuns`, as `CoveredModule.coveredCallRuns` gives).
-/

@[expose] public section

namespace CertiLean.Runtime

/-- A value other than `.heap cell`, renamed by `compactAddress cell`, owns `address` as often as
it owns `skipAddress cell address`, for every cell, address and value. -/
theorem Value.ownedAddressCount_rename_compactAddress {cell address : Address} {value : Value}
    (other : value ≠ .heap cell) :
    (value.rename (compactAddress cell)).ownedAddressCount address =
      value.ownedAddressCount (skipAddress cell address) := by
  cases value with
  | heap target =>
      have away : target ≠ cell := fun same => other (by rw [same])
      simp only [Value.rename, Value.ownedAddressCount]
      by_cases hit : target = skipAddress cell address
      · rw [ite_eq_left (by rw [hit, compactAddress_skipAddress]), ite_eq_left hit]
      · rw [ite_eq_right hit, ite_eq_right]
        intro same
        exact hit (by rw [← same, skipAddress_compactAddress away])
  | tagged => rfl
  | scalar => rfl

/-- Values other than `.heap cell`, renamed by `compactAddress cell`, own `address` as often as
they own `skipAddress cell address`, for every cell, address and list of values. -/
theorem ownedAddressCount_map_compactAddress {cell address : Address} :
    ∀ {values : List Value}, (∀ value ∈ values, value ≠ .heap cell) →
      ownedAddressCount address (values.map (Value.rename (compactAddress cell))) =
        ownedAddressCount (skipAddress cell address) values
  | [], _ => rfl
  | value :: values, away => by
      rw [List.map_cons, ownedAddressCount_cons, ownedAddressCount_cons,
        Value.ownedAddressCount_rename_compactAddress (away value List.mem_cons_self),
        ownedAddressCount_map_compactAddress fun other member =>
          away other (List.mem_cons_of_mem _ member)]

/-- The heap edges from `source` to `target` in the compact state are the heap edges from
`skipAddress cell source` to `skipAddress cell target`, for every state none of whose children is
`.heap cell`. -/
theorem Heap.ownedContribution_compactCell {state : State} {cell : Address}
    (away : ∀ holder object children, state.heap holder = some object →
      object.payload.synchronousChildren? = some children → ∀ value ∈ children, value ≠ .heap cell)
    (source target : Address) :
    (state.compactCell cell).heap.ownedContribution source target =
      state.heap.ownedContribution (skipAddress cell source) (skipAddress cell target) := by
  show (match (state.heap (skipAddress cell source)).map (HeapObject.rename (compactAddress cell))
      with
      | none => 0
      | some object => object.synchronousOwnedCount target) =
    (match state.heap (skipAddress cell source) with
      | none => 0
      | some object => object.synchronousOwnedCount (skipAddress cell target))
  cases lookup : state.heap (skipAddress cell source) with
  | none => rfl
  | some object =>
      show (match (object.payload.rename (compactAddress cell)).synchronousChildren? with
          | none => 0
          | some children => ownedAddressCount target children) =
        (match object.payload.synchronousChildren? with
          | none => 0
          | some children => ownedAddressCount (skipAddress cell target) children)
      rw [Payload.synchronousChildren?_rename]
      cases synchronous : object.payload.synchronousChildren? with
      | none => rfl
      | some children => exact ownedAddressCount_map_compactAddress (away _ _ _ lookup synchronous)

/-- The heap edges to `target` from below `bound` in the compact state are the heap edges to
`skipAddress cell target` from below `skipAddress cell bound`, for every state without an object at
`cell` and with no child `.heap cell`, and every bound. -/
theorem Heap.ownedCountUpTo_compactCell {state : State} {cell : Address}
    (absent : state.heap cell = none)
    (away : ∀ holder object children, state.heap holder = some object →
      object.payload.synchronousChildren? = some children → ∀ value ∈ children, value ≠ .heap cell)
    (target : Address) :
    ∀ bound, (state.compactCell cell).heap.ownedCountUpTo bound target =
      state.heap.ownedCountUpTo (skipAddress cell bound) (skipAddress cell target) := by
  have none_at : state.heap.ownedContribution cell (skipAddress cell target) = 0 := by
    unfold Heap.ownedContribution
    rw [absent]
  have keep : ∀ {address : Address}, address < cell → skipAddress cell address = address :=
    fun below => ite_eq_left below
  have move : ∀ {address : Address}, ¬address < cell → skipAddress cell address = address + 1 :=
    fun notBelow => ite_eq_right notBelow
  intro bound
  induction bound with
  | zero =>
      by_cases positive : 0 < cell
      · rw [keep positive]
        rfl
      · have zero : cell = 0 := Nat.eq_zero_of_not_pos positive
        subst zero
        rw [move positive, Heap.ownedCountUpTo_succ, none_at]
        rfl
  | succ bound ih =>
      rw [Heap.ownedCountUpTo_succ, ih, Heap.ownedContribution_compactCell away]
      by_cases below : bound + 1 < cell
      · rw [keep below, keep (Nat.lt_of_succ_lt below)]
        rfl
      · by_cases atCell : bound + 1 = cell
        · rw [move below, keep (by rw [← atCell]; exact Nat.lt_succ_self bound)]
          show _ = _ + _ + state.heap.ownedContribution (bound + 1) _
          rw [atCell, none_at]
          rfl
        · rw [move below, move fun less => atCell (Nat.le_antisymm less (Nat.not_lt.1 below))]
          rfl

/-- The heap edges to an address of the compact state are the heap edges to `skipAddress cell` of
it, for every state without an object at a cell below `next` and with no child `.heap cell`. -/
theorem State.compactCell_heapOwnedCount {state : State} {cell : Address}
    (absent : state.heap cell = none)
    (away : ∀ holder object children, state.heap holder = some object →
      object.payload.synchronousChildren? = some children → ∀ value ∈ children, value ≠ .heap cell)
    (cellBelow : cell < state.next) (target : Address) :
    (state.compactCell cell).heapOwnedCount target =
      state.heapOwnedCount (skipAddress cell target) := by
  show (state.compactCell cell).heap.ownedCountUpTo (state.next - 1) target =
    state.heap.ownedCountUpTo state.next (skipAddress cell target)
  have top := skipAddress_pred_add cellBelow 0
  simp only [Nat.add_zero] at top
  rw [Heap.ownedCountUpTo_compactCell absent away, top]

end CertiLean.Runtime

namespace CertiLean.Source.Ownership.Invariant

open CertiLean.Runtime

/-- No child of an object is `.heap cell` when every object has present children and there is no
object at `cell`, for every state. -/
theorem ChildrenPresent.child_ne {state : Runtime.State} {cell : Address}
    (children : ChildrenPresent state) (absent : state.heap cell = none) :
    ∀ holder object found, state.heap holder = some object →
      object.payload.synchronousChildren? = some found → ∀ value ∈ found, value ≠ .heap cell := by
  intro holder object found lookup synchronous value member same
  subst same
  obtain ⟨found', synchronous', presence⟩ := children holder object lookup
  rw [synchronous] at synchronous'
  cases synchronous'
  have present := presence _ member
  simp [PresentValue, absent] at present

/-- The compact state of a state without an object at `cell`, whose objects have present
children, has present children, for every state and cell. -/
theorem ChildrenPresent.compactCell {state : Runtime.State} {cell : Address}
    (children : ChildrenPresent state) (absent : state.heap cell = none) :
    ChildrenPresent (state.compactCell cell) := by
  intro address object lookup
  obtain ⟨original, lookupO, rfl⟩ := Option.map_eq_some_iff.1
    (show (state.heap (skipAddress cell address)).map (HeapObject.rename (compactAddress cell)) =
      some object from lookup)
  obtain ⟨found, synchronous, presence⟩ := children _ original lookupO
  refine ⟨found.map (Value.rename (compactAddress cell)), ?_, fun value member => ?_⟩
  · show (original.payload.rename (compactAddress cell)).synchronousChildren? = _
    rw [Payload.synchronousChildren?_rename, synchronous]
    rfl
  · obtain ⟨child, childMember, rfl⟩ := List.mem_map.1 member
    have present := presence child childMember
    cases child with
    | tagged => trivial
    | scalar => exact present.elim
    | heap target =>
        have other : target ≠ cell := by
          intro same
          subst same
          simp [PresentValue, absent] at present
        show ((state.heap (skipAddress cell (compactAddress cell target))).map
          (HeapObject.rename (compactAddress cell))).isSome
        rw [skipAddress_compactAddress other]
        simpa [PresentValue] using present

/-- **The compact state is at `Entry`.** A state at `Entry` (at itself) for `tokens`, with
present children, no object at a cell below `next`, has its compact state at `Entry` for the
tokens renamed by `compactAddress cell`, for every state, cell and list of tokens: no token is
`.heap cell`, the counts are the counts of the objects at `skipAddress cell` and so are the heap
edges (`State.compactCell_heapOwnedCount`). -/
theorem Entry.compactCell {tokens : List Runtime.Value} {state : Runtime.State} {cell : Address}
    (entry : Entry tokens state state) (children : ChildrenPresent state)
    (absent : state.heap cell = none) (cellBelow : cell < state.next) :
    Entry (tokens.map (Value.rename (compactAddress cell))) (state.compactCell cell)
      (state.compactCell cell) := by
  have tokensAway : ∀ value ∈ tokens, value ≠ .heap cell := by
    intro value member same
    subst same
    have live := entry.live cell member
    rw [absent] at live
    exact absurd live (by simp)
  refine Entry.refl ?_ ?_ ?_
  · intro address object lookup
    obtain ⟨original, lookupO, rfl⟩ := Option.map_eq_some_iff.1
      (show (state.heap (skipAddress cell address)).map (HeapObject.rename (compactAddress cell)) =
        some object from lookup)
    exact lt_pred_of_skipAddress_lt cellBelow (entry.below _ original lookupO)
  · intro address object references lookup counted
    obtain ⟨original, lookupO, rfl⟩ := Option.map_eq_some_iff.1
      (show (state.heap (skipAddress cell address)).map (HeapObject.rename (compactAddress cell)) =
        some object from lookup)
    have bound := entry.covers _ original references lookupO counted
    rw [ownedAddressCount_map_compactAddress tokensAway,
      State.compactCell_heapOwnedCount absent (children.child_ne absent) cellBelow]
    simpa using bound
  · intro address member
    obtain ⟨token, tokenMember, same⟩ := List.mem_map.1 member
    cases token with
    | heap target =>
        cases same
        have other : target ≠ cell := fun atCell => tokensAway _ tokenMember (by rw [atCell])
        show ((state.heap (skipAddress cell (compactAddress cell target))).map
          (HeapObject.rename (compactAddress cell))).isSome
        rw [skipAddress_compactAddress other]
        simpa using entry.live target tokenMember
    | tagged => cases same
    | scalar => cases same

end CertiLean.Source.Ownership.Invariant

namespace CertiLean.Runtime

/-- The compact state of a `State.KindHeap kind` is one, for every state and cell, at every `kind`
that renaming keeps: renaming keeps the header of every object. -/
theorem State.KindHeap.compactCell {kind : Payload → Prop} {state : State} {cell : Address}
    (heap : state.KindHeap kind)
    (rename : ∀ payload, kind payload → kind (payload.rename (compactAddress cell))) :
    (state.compactCell cell).KindHeap kind := by
  intro address object lookup
  obtain ⟨original, lookupO, rfl⟩ := Option.map_eq_some_iff.1
    (show (state.heap (skipAddress cell address)).map (HeapObject.rename (compactAddress cell)) =
      some object from lookup)
  exact (heap _ original lookupO).imp id
    fun ⟨references, counted, payload⟩ => ⟨references, counted, rename _ payload⟩

/-- Renaming keeps a constructor payload a constructor payload. -/
theorem Payload.Constructor.rename {payload : Payload} (constructor : payload.Constructor)
    (rename : Address → Address) : (payload.rename rename).Constructor := by
  obtain ⟨objectFields, usizeFields, scalarBytes, rfl⟩ := constructor
  exact ⟨_, _, _, rfl⟩

/-- The compact state of a cascade heap is a cascade heap, for every state and cell: renaming
keeps the header and the constructor shape of every object. -/
theorem State.CascadeHeap.compactCell {state : State} {cell : Address}
    (cascade : state.CascadeHeap) : (state.compactCell cell).CascadeHeap :=
  (cascade.kindHeap.compactCell fun _ constructor => constructor.rename _).cascadeHeap

end CertiLean.Runtime

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.Runtime (compactAddress skipAddress skipAddress_compactAddress)

/-- The compact state has the room of the counts of the state, for every room, state and cell:
renaming keeps every header. -/
theorem CountsFit.compactCell {headroom : Nat} {state : CertiLean.Runtime.State}
    {cell : CertiLean.Runtime.Address} (fits : CountsFit headroom state) :
    CountsFit headroom (state.compactCell cell) := by
  intro address object lookup
  obtain ⟨original, lookupO, rfl⟩ := Option.map_eq_some_iff.1
    (show (state.heap (skipAddress cell address)).map
        (CertiLean.Runtime.HeapObject.rename (compactAddress cell)) = some object from lookup)
  exact fits _ original lookupO

/-- A renamed value has the generated type of the value, for every renaming, value and type. -/
theorem GeneratedValueType.rename (rename : SourceAddress → SourceAddress) {value : SourceValue}
    {type : Lean.Expr} (typed : GeneratedValueType value type) :
    GeneratedValueType (value.rename rename) type := by
  cases value with
  | heap address =>
    cases typed
    exact .heap _ _ ‹_›
  | tagged _ => exact typed
  | scalar _ => exact typed

/-- Renamed arguments have the generated types of the parameters, for every renaming, list of
parameters and list of arguments. -/
theorem ParametersTyped.rename (rename : SourceAddress → SourceAddress) :
    ∀ {parameters : List (Param .impure)} {arguments : List SourceValue},
      ParametersTyped parameters arguments →
        ParametersTyped parameters (arguments.map (CertiLean.Runtime.Value.rename rename))
  | _, _, .nil => .nil
  | _, _, .cons head tail => .cons (head.rename rename) (tail.rename rename)

/-- The fast-arm fact with the owned locals `owned` is the fast-arm fact with no owned local and
their values in front of the frame, for every frame, list of owned locals, cell, pending fields
and state: every field reads the owned locals only through their values. -/
theorem ResetCellFact.toFrame {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} (holds : ResetCellFact frame owned cell pending state) :
    ResetCellFact (owned.filterMap state.read ++ frame) [] cell pending state where
  covers := holds.covers
  owners := holds.owners
  exclusive := ResetCellsFact.exclusive holds
  live := holds.live
  below := holds.below
  cascade := holds.cascade
  present := ResetCellsFact.present holds

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}

/-- At the fast-arm fact of a reset block with no pending field, the state is at `CellOut` for the
reuse cell and its object, for every frame, list of owned locals, cell and state: the object is
that of `exclusive`, the heap lies below `next`, no other object has an edge to the cell
(`ResetCellFact.cellEdges`) and every other object has synchronous children (`present`). -/
theorem ResetCellFact.cellOut {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    (holds : ResetCellFact frame owned cell [] state) :
    ∃ object, state.CellOut cell object :=
  let ⟨object, lookup, _⟩ := holds.exclusive
  ⟨object, lookup, holds.below, holds.cellEdges, fun holder found other lookupH =>
    let ⟨children, synchronous, _⟩ := holds.present holder found other lookupH
    ⟨children, synchronous⟩⟩

/-- **A call beside the reuse cell with three levels of images is a counted C run.** Let `runs`
be covered calls of `primitives.call` (`CoveredCallRuns`). A call of a name that the signatures map
to `signature`, on arguments of the parameter types, none of them `.heap cell` and all allocated,
at three levels of its images (`CallImages primitives.call 3`), from a state at the fast-arm fact
of a reset block for the owned arguments and a frame (`ResetCellFact`, with no pending field), is
a counted C run of the callee's C function from `headroom + signature.cost` to `headroom`, for
every program, runtime, primitives, set of signatures, callee, arguments, state, frame, cell and
headroom with `1 + (headroom + signature.cost) < 2 ^ 31`. Its image with no locals, then without
the cell, then in the compact state is a call of `primitives.call`; the compact state is at
`Entry` for the renamed owned arguments and frame (`ResetCellFact.eraseCell`,
`Entry.compactCell`), where `runs` gives the C run, and `CountedClightCallRun.expandCell` carries
it back beside the cell. -/
theorem CoveredCallRuns.runImages {primitives : CertiLean.Runtime.Primitives}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value}
    {cell : CertiLean.Runtime.Address}
    (signature_eq : signatures name = some signature)
    (typed : ParametersTyped signature.callee.declaration.params.toList values)
    (holds : ResetCellFact
      (CertiLean.Runtime.ownedArguments
        (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame) [] cell []
      state)
    (away : ∀ value ∈ values, value ≠ .heap cell)
    (allocated : ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
      (state.heap address).isSome)
    (step : CertiLean.Runtime.CallImages primitives.call 3 name values state finalState result)
    {headroom : Nat} (bounded : 1 + (headroom + signature.cost) < 2 ^ 31) :
    CountedClightCallRun program runtime projectionIds signature.callee.lowered.function
      (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
      headroom values state finalState result := by
  obtain ⟨object, out⟩ := holds.cellOut
  have cleared : CertiLean.Runtime.State.CellOut { state with locals := fun _ => none } cell
      object :=
    ⟨out.lookup, out.belowNext, out.edges, out.synchronous⟩
  obtain ⟨erased, framed, -, grown, restored, -, resultAway, -⟩ :=
    (step.2.1 fun _ => none).2.2.1 cell object cleared away
  obtain ⟨compact, compactStep, renamed, -⟩ :=
    framed.2.2.2 (cleared.heapRenamedOn_compactCell fun _ found => nomatch found)
      (fun value member => CertiLean.Runtime.Value.supportIn_ne (away value member))
  obtain ⟨erasedEntry, erasedChildren, erasedCascade⟩ := holds.eraseCell
  have absent : (state.eraseObject cell).heap cell = none :=
    CertiLean.Runtime.Heap.erase_self _ _
  have compactEntry := erasedEntry.compactCell erasedChildren absent out.cell_lt
  have kept :
      (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) values).filter
          (fun value => value ≠ .heap cell) =
        CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow)) values :=
    List.filter_eq_self.2 fun value member => by
      simpa using away value
        ((CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
  rw [List.filterMap_nil, List.nil_append, List.filter_append, kept, List.map_append,
    ← CertiLean.Runtime.ownedArguments_map] at compactEntry
  have compactRun := (runs.run (frame := (frame.filter fun value => value ≠ .heap cell).map
      (CertiLean.Runtime.Value.rename (compactAddress cell))) signature_eq
    (typed.rename _) ?_ ?_ ?_ compactStep.toBase).2 headroom bounded
  · exact (CountedClightCallRun.expandCell cleared away renamed grown resultAway
      (Nat.le_add_right _ _) GeneratedValueType.of_rename compactRun).ofSameHeap rfl rfl
        (congrArg CertiLean.Runtime.State.heap restored :)
        (congrArg CertiLean.Runtime.State.next restored :)
  · exact CertiLean.Source.Ownership.Invariant.Entry.refl compactEntry.below compactEntry.covers
      compactEntry.live
  · exact ⟨erasedChildren.compactCell absent, erasedCascade.compactCell⟩
  intro address member
  obtain ⟨value, inValues, same⟩ := List.mem_map.1 member
  cases value with
  | heap target =>
      cases same
      have other : target ≠ cell := fun atCell => away _ inValues (by rw [atCell])
      show ((state.heap.erase cell (skipAddress cell (compactAddress cell target))).map
        (CertiLean.Runtime.HeapObject.rename (compactAddress cell))).isSome
      rw [skipAddress_compactAddress other, CertiLean.Runtime.Heap.erase_other _ _ _ other]
      simpa using allocated target inValues
  | tagged => cases same
  | scalar => cases same

/-- **A covered closed call beside the reuse cell is a counted C run.** Let `runs` be covered
closed calls over the modeled externs (`CoveredCallRuns`, as `CoveredModule.coveredCallRuns`
gives for every covered module). A closed call of a name that the signatures map to `signature`,
on arguments of the parameter types, none of them `.heap cell` and all allocated, from a state at
the fast-arm fact of a reset block for the owned arguments and a frame (`ResetCellFact`, with no
pending field), is a counted C run of the callee's C function from `headroom + signature.cost` to
`headroom`, for every program, runtime, set of signatures, callee, arguments, state, frame, cell
and headroom with `1 + (headroom + signature.cost) < 2 ^ 31`: the closed calls are at every level
of their images (`Source.Model.prims_closeCallsAt_callImages`), so `CoveredCallRuns.runImages`
applies. -/
theorem CoveredCallRuns.runAround (globals : GlobalInfo) (P : List (Decl .impure))
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds
      (Source.Model.prims.closeCallsAt globals P) signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value} {frame : List CertiLean.Runtime.Value}
    {cell : CertiLean.Runtime.Address}
    (signature_eq : signatures name = some signature)
    (typed : ParametersTyped signature.callee.declaration.params.toList values)
    (holds : ResetCellFact
      (CertiLean.Runtime.ownedArguments
        (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame) [] cell []
      state)
    (away : ∀ value ∈ values, value ≠ .heap cell)
    (allocated : ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
      (state.heap address).isSome)
    (step : (Source.Model.prims.closeCallsAt globals P).call name values state finalState result)
    {headroom : Nat} (bounded : 1 + (headroom + signature.cost) < 2 ^ 31) :
    CountedClightCallRun program runtime projectionIds signature.callee.lowered.function
      (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
      headroom values state finalState result :=
  runs.runImages signature_eq typed holds away allocated
    (Source.Model.prims_closeCallsAt_callImages globals P 3 step) bounded

end CertiLean.CompCert.V318.Concrete.Runtime
