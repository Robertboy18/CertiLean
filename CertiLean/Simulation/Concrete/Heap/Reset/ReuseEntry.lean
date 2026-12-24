/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Reset.Join
import CertiLean.Simulation.Concrete.Heap.Run.Reuse

/-!
# The entry facts of the body of a `resetjp` block

Lean's reset and reuse expansion of an owned discriminant `x` declares the join point
`jp resetjp t f := (jp reusejp z := body; cases f ...)`, whose fast arm passes the cell of `x` as
the token `t` and the flag `0`, and whose slow arm passes the erased value and the flag `1`. This
module states the facts at the entry of the body of `resetjp` and their steps across the `let`s of
that body; the counted runs of the block are in `CertiLean.Simulation.Concrete.Heap.Covered.Reuse`.

* `ResetPositions.write`: writing a local whose name is not that of `x` or of a local of `masked`
  keeps the field positions of a reset.
* `ResetCellsFact.bindMove`: binding the value of an owned local `y` to the one parameter of a
  join point moves the ownership of `y` to the parameter, at open reuse cells and pending values;
  `CoveredFact.bindMove` is its case at no cell and no pending value.
* `ResetReuseEntry`: the fact at the entry of the body of `resetjp`: after the fast arm, the flag
  reads `0` and the token owns the reuse cell, whose fields at `indices` are the values of the
  locals `masked`; after the slow arm, the flag reads `1` and the locals `masked` and the other
  owned locals are covered.
* `ResetReuseEntryHeld`: `ResetReuseEntry` with the owned locals `held` apart from the locals
  `masked` whose values are the fields of the reuse cell at `indices`; `ResetReuseEntry` is its
  abbreviation at the owned locals `masked ++ owned`.
* `ResetReuseEntryHeldCells`: `ResetReuseEntryHeld` while the reuse cells `cells` of enclosing
  reset blocks stay open (`ResetCellsFact`); `ResetReuseEntryHeld` is its abbreviation at no open
  cell.
* `ResetReuseEntryHeldCells.constructorLet`: a constructor `let` of owned locals of object type in
  the body of `resetjp` keeps `ResetReuseEntryHeldCells` at the open reuse cells of enclosing reset
  blocks, each named by a frame value, with the new local owned in place of its arguments (on the
  fast arm the reuse cell keeps its object and no count gains its edges);
  `ResetReuseEntry.constructorLet` is its case at no open cell and at the owned locals
  `masked ++ owned`. `ResetCellsFact.allocateConstructor` and
  `ResetCellsFact.constructorLet` are the steps at several open reuse cells, each named by the
  value of an owned local that stays or by a frame value; the lemmas at one cell are their cases
  `[cell]`.
* `ResetCellsKindFact.allocate`: allocating a single-threaded object of count 1 and of kind `kind`
  whose synchronous children are the values of owned locals keeps it, with the new local owned in
  their place; `ResetCellsFact.allocateConstructor` is its case at constructor payloads.
* `ResetReuseEntryHeldCells.naturalLet`: a `let` of a `Nat` literal below `UInt32.size` at the
  entry of the body of `resetjp` keeps `ResetReuseEntryHeldCells`, with the new local owned (by
  `ResetReuseEntryHeldCells.writeOwned`: the literal is a tagged value, which owns no count);
  `ResetReuseEntry.naturalLet` is its case at no open cell. `ResetReuseEntryHeldCells.perm`
  reorders the owned locals.
* `ResetCellsFact.replaceObject`: replacing an object by one with the same header and the same
  synchronous children keeps `ResetCellsFact`; `ResetCellsFact.scalarSet` and
  `ResetCellsFact.usizeSet` are its cases at the scalar and machine-word stores.
* `map_eq_of_mem_zip`: two lists with equal images map each pair of their zip to the same value;
  `evalArgs_single`: the value of the one argument `.fvar y` is one value, read by `y`.
* `ResetLets`: a list of constructor and literal `let`s and of `let`s of boxed scalars (`◾` or a
  constructor without runtime fields), with the lists of masked and owned locals after each;
  `ResetLiterals`: the literal premises when one of them binds a literal or a boxed scalar
  (`ResetLiterals.of_ctor`, `ResetLiterals.of_refinement`); `ResetLets.countedAt_constructorLet`
  and `ResetLets.countedAt_naturalLet`: after a constructor or literal `let`, the counted locals
  stay counted and so is its local (by `State.CountedAt.write`, `.write_unheaped`, `.cons_write`).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
/-- Writing a local whose name is neither that of `x` nor that of a local of `masked` keeps
`ResetPositions x released masked indices`, for every list of projections, list of indices, state
and value: the heap stays, and so do the values of `x` and of `masked`. -/
theorem ResetPositions.write {x localId : FVarId} {released : List (FVarId × Nat)}
    {masked : List FVarId} {indices : List Nat} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ResetPositions x released masked indices state) (originFresh : x.name ≠ localId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ localId.name) :
    ResetPositions x released masked indices (state.write localId value) := by
  obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, maskedReads,
    positions⟩ := holds
  refine ⟨cell, object, fields, usizeFields, scalarBytes, ?_, lookup, payload, ?_, positions⟩
  · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ originFresh]
    exact read
  · rw [← maskedReads]
    exact List.map_congr_left fun other member =>
      CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ (maskedFresh other member)

/-- Two lists with equal images map each pair of their zip to the same value. -/
theorem map_eq_of_mem_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {as : List α} {bs : List β}, as.map f = bs.map g →
      ∀ pair ∈ as.zip bs, f pair.1 = g pair.2
  | [], _, _, _, member => by simp at member
  | _ :: _, [], _, _, member => by simp at member
  | _ :: _, _ :: _, same, pair, member => by
      simp only [List.map_cons, List.cons.injEq] at same
      rw [List.zip_cons_cons] at member
      rcases List.mem_cons.mp member with rfl | member
      · exact same.1
      · exact map_eq_of_mem_zip same.2 pair member

/-- The value of the one argument `.fvar y`: one value, read by `y`. -/
theorem evalArgs_single {rt : RuntimeModel} {state : rt.State} {y : FVarId}
    {values : List rt.Value} (evaluated : EvalArgs rt state [.fvar y] values) :
    ∃ value, values = [value] ∧ rt.read state y = some value := by
  cases evaluated with
  | cons head tail =>
      cases tail
      exact ⟨_, rfl, EvalArg.fvar_read head⟩

/-- **The move into a join parameter at open reuse cells.** Binding the value of the owned local
`y` to the one parameter `parameter` of a join point moves the ownership of `y` to the parameter
and keeps `ResetCellsFact`, for every frame, list of other owned locals, list of cells, pending
values, list of values and pair of states, when no other owned local has the name of the
parameter: the parameter reads the value that `y` read, and the binding keeps the heap and the
values of the other owned locals. -/
theorem ResetCellsFact.bindMove {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {y : FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {parameter : Param .impure} {arguments : Array (Arg .impure)}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame (y :: owned) cells pending state)
    (shape : arguments.toList = [.fvar y])
    (fresh : ∀ other ∈ owned, other.name ≠ parameter.fvarId.name)
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound :
      CertiLean.bindParams (Runtime.model primitives) [parameter] values state =
        some boundState) :
    ResetCellsFact frame (parameter.fvarId :: owned) cells pending boundState := by
  rw [shape] at evaluated
  obtain ⟨value, rfl, read⟩ :
      ∃ value : CertiLean.Runtime.Value, values = [value] ∧ state.read y = some value :=
    evalArgs_single evaluated
  obtain rfl : state.write parameter.fvarId value = boundState := Option.some.inj bound
  have written : (state.write parameter.fvarId value).read parameter.fvarId = some value := by
    rw [CertiLean.Runtime.State.read_write]
    simp
  have roots : (parameter.fvarId :: owned).filterMap (state.write parameter.fvarId value).read =
      (y :: owned).filterMap state.read := by
    rw [List.filterMap_cons_some written, List.filterMap_cons_some read,
      Source.Ownership.Invariant.filterMap_read_write fresh]
  refine ⟨?_, ?_, holds.exclusive, ?_, holds.below, holds.cascade.write _ _, holds.present⟩
  · rw [roots]
    exact holds.covers
  · rw [roots]
    exact holds.owners
  · rw [roots]
    exact holds.live

/-- **The move into a join parameter.** Binding the value of the owned local `y` to the one
parameter `parameter` of a join point moves the ownership of `y` to the parameter, for every frame,
list of other owned locals, list of values and pair of states, when no other owned local has the
name of the parameter: the case of no open cell and no pending value of
`ResetCellsFact.bindMove` (`ResetCellsFact.nil_iff`). -/
theorem CoveredFact.bindMove {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {y : FVarId}
    {parameter : Param .impure} {arguments : Array (Arg .impure)}
    {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
    (holds : CoveredFact frame (y :: owned) state)
    (shape : arguments.toList = [.fvar y])
    (fresh : ∀ other ∈ owned, other.name ≠ parameter.fvarId.name)
    (evaluated : EvalArgs (Runtime.model primitives) state arguments.toList values)
    (bound :
      CertiLean.bindParams (Runtime.model primitives) [parameter] values state =
        some boundState) :
    CoveredFact frame (parameter.fvarId :: owned) boundState :=
  ResetCellsFact.nil_iff.mp
    (ResetCellsFact.bindMove (ResetCellsFact.nil_iff.mpr holds) shape fresh evaluated bound)

/-- `ResetReuseEntryHeldCells context frame held masked indices size token flag cells state`: the
fact at the entry of the reuse switch of a `resetjp` join point with the parameters `token` and
`flag`, whose owned locals are `held`, inside the body of enclosing reset blocks whose reuse cells
`cells` are open. After the fast arm (`flag` reads `0`): `ResetCellsFact` with no pending field at
the owned locals `token :: held` and the cells `cell :: cells`, `token` reads the reuse cell `cell`,
which holds a constructor with `size` object fields, none an unboxed scalar, whose fields at
`indices` are the values of the locals `masked`. After the slow arm (`flag` reads `1`):
`ResetCellsFact` with no pending field at the owned locals `held` and the cells `cells`, none of
which holds an unboxed scalar at an object type (`ObjectLocalsBoxed`). -/
def ResetReuseEntryHeldCells (context : Direct.Context) (frame : List CertiLean.Runtime.Value)
    (held masked : List FVarId) (indices : List Nat) (size : Nat) (token flag : FVarId)
    (cells : List CertiLean.Runtime.Address) (state : CertiLean.Runtime.State) : Prop :=
  (∃ (cell : CertiLean.Runtime.Address) (fields : List CertiLean.Runtime.Value),
    state.read flag = some (.scalar (.uint8 0)) ∧
    ResetCellsFact frame (token :: held) (cell :: cells) [] state ∧
    state.read token = some (.heap cell) ∧
    (∃ object usizeFields scalarBytes, state.heap cell = some object ∧
      object.payload = .constructor fields usizeFields scalarBytes) ∧
    masked.map state.read = indices.map (fun index => fields[index]?) ∧
    (∀ value ∈ fields, ∀ scalar, value ≠ .scalar scalar) ∧ fields.length = size) ∨
  (state.read flag = some (.scalar (.uint8 1)) ∧ ResetCellsFact frame held cells [] state ∧
    ObjectLocalsBoxed context held state)

/-- `ResetReuseEntryHeld context frame held masked indices size token flag state`: the fact at the
entry of the reuse switch of a `resetjp` join point with the parameters `token` and `flag`, whose
owned locals are `held`, with no open reuse cell of an enclosing reset block: the abbreviation of
`ResetReuseEntryHeldCells` at no cell. After the fast arm (`flag` reads `0`): the fast-arm fact with
no pending field at the owned locals `token :: held`, `token` reads the reuse cell, which holds a
constructor with `size` object fields, none an unboxed scalar, whose fields at `indices` are the
values of the locals `masked`. After the slow arm (`flag` reads `1`): `ResetCellsFact` at no cell
and no pending field, which is the covered fact of `held` (`ResetCellsFact.nil_iff`), and none of
`held` holds an unboxed scalar at an object type (`ObjectLocalsBoxed`). -/
abbrev ResetReuseEntryHeld (context : Direct.Context) (frame : List CertiLean.Runtime.Value)
    (held masked : List FVarId) (indices : List Nat) (size : Nat) (token flag : FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  ResetReuseEntryHeldCells context frame held masked indices size token flag [] state

/-- `ResetReuseEntry context frame owned masked indices size token flag state`: the fact at the
entry of the body of a `resetjp` join point with the parameters `token` and `flag`. After the fast
arm (`flag` reads `0`): the fast-arm fact with no pending field at the owned locals
`token :: (masked ++ owned)`, `token` reads the reuse cell, which holds a constructor with `size`
object fields, none an unboxed scalar, whose fields at `indices` are the values of the locals
`masked`. After the slow arm (`flag` reads `1`): `ResetCellsFact` at no cell and no pending field,
which is the covered fact of `masked ++ owned` (`ResetCellsFact.nil_iff`), none of which holds an
unboxed scalar at an object type (`ObjectLocalsBoxed`). It is the abbreviation of
`ResetReuseEntryHeld` at the owned locals `masked ++ owned`. -/
abbrev ResetReuseEntry (context : Direct.Context) (frame : List CertiLean.Runtime.Value)
    (owned masked : List FVarId) (indices : List Nat) (size : Nat) (token flag : FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  ResetReuseEntryHeld context frame (masked ++ owned) masked indices size token flag state

/-- No object outside `cells` has an edge into `next` when the objects outside `cells` have
present children and the heap lies below `next`: the children of an object outside `cells` are
present, so below `next`; the edges of `cells` are not counted. -/
theorem heapOwnedCountExcept_next_of_present {state : CertiLean.Runtime.State}
    {cells : List CertiLean.Runtime.Address} (below : state.HeapBelowNext)
    (present : ∀ holder object, holder ∉ cells → state.heap holder = some object →
      ∃ children, object.payload.synchronousChildren? = some children ∧
        ∀ value ∈ children, CertiLean.Source.Ownership.Invariant.PresentValue state value) :
    state.heapOwnedCountExcept cells state.next = 0 := by
  have zero : ∀ source, source ∉ cells →
      state.heap.ownedContribution source state.next = 0 := by
    intro source outside
    unfold CertiLean.Runtime.Heap.ownedContribution
    split
    · rfl
    · next object lookup =>
        obtain ⟨children, synchronous, presence⟩ := present source object outside lookup
        simp only [CertiLean.Runtime.HeapObject.synchronousOwnedCount, synchronous]
        apply CertiLean.Runtime.ownedAddressCount_eq_zero
        intro member
        obtain ⟨found, foundLookup⟩ := Option.isSome_iff_exists.mp (presence _ member)
        exact Nat.lt_irrefl _ (below _ found foundLookup)
  have bounded : ∀ bound, state.heap.ownedCountUpToExcept cells bound state.next = 0 := by
    intro bound
    induction bound with
    | zero => rfl
    | succ bound ih =>
        simp only [CertiLean.Runtime.Heap.ownedCountUpToExcept, ih, Nat.zero_add]
        split
        · rfl
        · rename_i outside
          exact zero bound outside
  exact bounded state.next

/-- Allocating a single-threaded object of count 1 whose payload has kind `kind` keeps
`State.KindHeap kind`, for every kind, state and object. -/
theorem _root_.CertiLean.Runtime.State.KindHeap.allocate
    {kind : CertiLean.Runtime.Payload → Prop} {state : CertiLean.Runtime.State}
    (heap : state.KindHeap kind) {object : CertiLean.Runtime.HeapObject}
    (references : object.header.references = .singleThreaded 1) (payload : kind object.payload) :
    (state.allocate object).1.KindHeap kind := by
  intro address found lookup
  by_cases same : address = state.next
  · subst same
    rw [CertiLean.Runtime.State.allocate_lookup] at lookup
    cases lookup
    exact .inr ⟨1, references, payload⟩
  · rw [CertiLean.Runtime.State.allocate_preserves_lookup state _ address same] at lookup
    exact heap address found lookup

/-- **An allocation on the fast arms of nested reset blocks.** Allocating a single-threaded object
of count 1 whose synchronous children are the values of the owned locals `consumed` (tagged values
or present objects) and whose payload has kind `kind`, and binding it to a new local `resultId`,
keeps `ResetCellsKindFact kind` at the open reuse cells with no pending field, with `resultId` in
the place of `consumed`, when the value of an owned local that stays or a frame value names each
cell, for every kind, frame, split of the owned locals, list of cells, state and object. -/
theorem ResetCellsKindFact.allocate {kind : CertiLean.Runtime.Payload → Prop}
    {frame : List CertiLean.Runtime.Value}
    {consumed kept : List FVarId} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {resultId : FVarId}
    {object : CertiLean.Runtime.HeapObject}
    (holds : ResetCellsKindFact kind frame (consumed ++ kept) cells [] state)
    (named : ∀ cell ∈ cells,
      CertiLean.Runtime.Value.heap cell ∈ kept.filterMap state.read ++ frame)
    (fieldsPresent : ∀ value ∈ consumed.filterMap state.read,
      CertiLean.Source.Ownership.Invariant.PresentValue state value)
    (references : object.header.references = .singleThreaded 1)
    (children : object.payload.synchronousChildren? = some (consumed.filterMap state.read))
    (payload : kind object.payload)
    (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    ResetCellsKindFact kind frame (resultId :: kept) cells []
      ((state.allocate object).1.write resultId (.heap state.next)) := by
  have nextOut : state.next ∉ cells := holds.owners.next_not_mem holds.below
  have cellNe : ∀ cell ∈ cells, cell ≠ state.next := fun _ member same =>
    nextOut (same ▸ member)
  have others : ∀ address, address ≠ state.next →
      (state.allocate object).1.heap address = state.heap address := fun address same =>
    CertiLean.Runtime.State.allocate_preserves_lookup state _ address same
  have roots : (consumed ++ kept).filterMap state.read ++ frame =
      [] ++ consumed.filterMap state.read ++ (kept.filterMap state.read ++ frame) := by
    rw [List.filterMap_append, List.nil_append, List.append_assoc]
  have covers : state.CoversExcept cells
      ([] ++ consumed.filterMap state.read ++ (kept.filterMap state.read ++ frame)) [] := by
    have unfolded := holds.covers
    rw [List.nil_append, roots] at unfolded
    exact unfolded
  have notNext : CertiLean.Runtime.Value.heap state.next ∉
      [] ++ consumed.filterMap state.read ++ (kept.filterMap state.read ++ frame) ++ [] := by
    intro member
    rw [List.append_nil, ← roots] at member
    obtain ⟨found, foundLookup⟩ := Option.isSome_iff_exists.mp (holds.live _ member)
    exact Nat.lt_irrefl _ (holds.below _ found foundLookup)
  have count : object.header.references.count? = some 1 := by
    rw [references]
    rfl
  have moved := CertiLean.Runtime.State.CoversExcept.allocate count children covers
    nextOut (CertiLean.Runtime.ownedAddressCount_eq_zero notNext)
    (heapOwnedCountExcept_next_of_present holds.below holds.present)
  have head : ((state.allocate object).1.write resultId (.heap state.next)).read resultId =
      some (.heap state.next) := by
    rw [CertiLean.Runtime.State.read_write]
    simp
  have values : (resultId :: kept).filterMap
      ((state.allocate object).1.write resultId (.heap state.next)).read =
      .heap state.next :: kept.filterMap state.read := by
    rw [List.filterMap_cons, head,
      CertiLean.Source.Ownership.Invariant.filterMap_read_write fresh]
    rfl
  have grown : ∀ address, (state.heap address).isSome →
      (((state.allocate object).1.write resultId (.heap state.next)).heap address).isSome :=
    fun _ found => state.allocate_isSome object found
  refine ⟨?_, ?_, fun cell member => ?_, ?_, ?_, ?_, ?_, fun cell member found lookup =>
    holds.cellsConstructor cell member found ((others cell (cellNe cell member)).symm.trans lookup)⟩
  · rw [values, List.nil_append]
    exact moved
  · rw [values]
    refine CertiLean.Runtime.State.CellsOwnedBy.of_exclusive fun cell member => ?_
    obtain ⟨cellObject, cellLookup, exclusive⟩ := holds.exclusive cell member
    exact ⟨cellObject, (others cell (cellNe cell member)).trans cellLookup, exclusive,
      List.mem_cons_of_mem _ (named cell member)⟩
  · obtain ⟨cellObject, cellLookup, exclusive⟩ := holds.exclusive cell member
    exact ⟨cellObject, (others cell (cellNe cell member)).trans cellLookup, exclusive⟩
  · rw [values]
    intro address member
    rcases List.mem_cons.mp member with same | rest
    · cases same
      show ((state.allocate object).1.heap state.next).isSome = true
      rw [CertiLean.Runtime.State.allocate_lookup]
      rfl
    · refine grown address (holds.live address ?_)
      rw [List.filterMap_append, List.append_assoc]
      exact List.mem_append_right _ rest
  · exact (state.allocate_heapBelowNext _ holds.below).write _ _
  · exact (holds.cascade.allocate references payload).write _ _
  · intro holder found outside lookup
    by_cases same : holder = state.next
    · subst same
      have atNext : (state.allocate object).1.heap state.next = some found := lookup
      rw [CertiLean.Runtime.State.allocate_lookup] at atNext
      cases atNext
      exact ⟨consumed.filterMap state.read, children, fun value member =>
        (fieldsPresent value member).mono grown⟩
    · have old : state.heap holder = some found := (others holder same).symm.trans lookup
      obtain ⟨children, synchronous, presence⟩ := holds.present holder found outside old
      exact ⟨children, synchronous, fun value member => (presence value member).mono grown⟩

/-- **A constructor on the fast arms of nested reset blocks.** Allocating a constructor whose object
fields are the values of the owned locals `consumed`, tagged values or present objects, and binding
it to a new local `resultId` keeps `ResetCellsFact` at the open reuse cells `cells` with no pending
field, with `resultId` in the place of `consumed`, when the value of an owned local that stays or a
frame value names each cell (`named`), for every frame, split of the owned locals, list of cells
and state: `ResetCellsKindFact.allocate` at constructor payloads (`ResetCellsFact.kindFact`,
`ResetCellsKindFact.cellsFact`); the new object is a single-threaded constructor of count 1 whose
synchronous children are its object fields. -/
theorem ResetCellsFact.allocateConstructor {frame : List CertiLean.Runtime.Value}
    {consumed kept : List FVarId} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {resultId : FVarId}
    (holds : ResetCellsFact frame (consumed ++ kept) cells [] state)
    (named : ∀ cell ∈ cells,
      CertiLean.Runtime.Value.heap cell ∈ kept.filterMap state.read ++ frame)
    (fieldsPresent : ∀ value ∈ consumed.filterMap state.read,
      CertiLean.Source.Ownership.Invariant.PresentValue state value)
    (info : CtorInfo) (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    ResetCellsFact frame (resultId :: kept) cells []
      ((state.allocateConstructor info (consumed.filterMap state.read)).1.write resultId
        (.heap state.next)) :=
  (holds.kindFact.allocate named fieldsPresent rfl rfl ⟨_, _, _, rfl⟩ fresh).cellsFact

/-- **A constructor on the fast arm.** Allocating a constructor whose object fields are the values
of the owned locals `consumed`, tagged values or present objects, and binding it to a new local
`resultId` keeps the fast-arm fact at the reuse cell `cell` with no pending field, with `resultId`
in the place of `consumed`, when an owned local `token` that stays reads `.heap cell`, for every
frame, split of the owned locals, cell and state: `ResetCellsFact.allocateConstructor` at
`[cell]`. -/
theorem ResetCellFact.allocateConstructor {frame : List CertiLean.Runtime.Value}
    {consumed kept : List FVarId} {cell : CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {token resultId : FVarId}
    (holds : ResetCellFact frame (consumed ++ kept) cell [] state)
    (tokenKept : token ∈ kept) (tokenRead : state.read token = some (.heap cell))
    (fieldsPresent : ∀ value ∈ consumed.filterMap state.read,
      CertiLean.Source.Ownership.Invariant.PresentValue state value)
    (info : CtorInfo) (fresh : ∀ other ∈ kept, other.name ≠ resultId.name) :
    ResetCellFact frame (resultId :: kept) cell []
      ((state.allocateConstructor info (consumed.filterMap state.read)).1.write resultId
        (.heap state.next)) :=
  ResetCellsFact.allocateConstructor (holds := holds)
    (fun _ member => by
      rw [List.mem_singleton.mp member]
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨token, tokenKept, tokenRead⟩))
    fieldsPresent info fresh


/-- **A constructor `let` on the fast arms of nested reset blocks.** A constructor `let y := ctor
info xs` with a runtime field, whose arguments `xs` are the owned locals `consumed` of object type,
keeps `ResetCellsFact` at the open reuse cells with no pending field, with `y` an owned local in the
place of `consumed` (the other owned locals are `kept`; the value of one of them or a frame value
names each cell), from a state with no unboxed scalar in an owned local of object type
(`ObjectLocalsBoxed`), for every frame, split of the owned locals, list of cells and evaluation: the
values of `consumed` are tagged values or present objects, and `ResetCellsFact.allocateConstructor`.
-/
theorem ResetCellsFact.constructorLet {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {cells : List CertiLean.Runtime.Address}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells [] state)
    (named : ∀ cell ∈ cells,
      CertiLean.Runtime.Value.heap cell ∈ kept.filterMap state.read ++ frame)
    (boxed : ObjectLocalsBoxed directContext owned state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetCellsFact frame (declaration.fvarId :: kept) cells []
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  rw [valueShape] at evaluation
  obtain ⟨values, argumentsEvaluation, rfl, rfl⟩ :=
    EvalLet.referenceConstructor_eq reference evaluation
  rw [arguments_eq] at argumentsEvaluation
  obtain rfl := argumentsEvaluation.filterMap_read
  have split : ResetCellsFact frame (consumed ++ kept) cells [] state :=
    holds.perm (reorder.filterMap _)
  have present :
      ∀ field ∈ consumed.filterMap state.read,
        CertiLean.Source.Ownership.Invariant.PresentValue state field := by
    intro field member
    obtain ⟨id, idMember, read⟩ := List.mem_filterMap.mp member
    cases field with
    | tagged _ => trivial
    | heap address =>
        exact split.live address
          (List.mem_append_left _
            (List.mem_filterMap.mpr ⟨id, List.mem_append_left _ idMember, read⟩))
    | scalar scalar =>
        obtain ⟨type, lookup, objectType⟩ := objectTypes id idMember
        rw [boxed (reorder.symm.subset (List.mem_append_left _ idMember)) read lookup] at objectType
        cases objectType
  exact split.allocateConstructor named present info fresh

/-- **A constructor `let` on the fast arm.** A constructor `let y := ctor info xs` with a runtime
field, whose arguments `xs` are the owned locals `consumed` of object type, keeps the fast-arm fact
at the reuse cell with no pending field, with `y` an owned local in the place of `consumed` (the
other owned locals are `kept`, among them the token `token` that reads the cell), from a state with
no unboxed scalar in an owned local of object type (`ObjectLocalsBoxed`), for every frame, split of
the owned locals, cell and evaluation: `ResetCellsFact.constructorLet` at `[cell]`. -/
theorem ResetCellFact.constructorLet {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned consumed kept : List FVarId} {cell : CertiLean.Runtime.Address} {token : FVarId}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : owned.Perm (consumed ++ kept))
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name) (tokenKept : token ∈ kept)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame owned cell [] state)
    (tokenRead : state.read token = some (.heap cell))
    (boxed : ObjectLocalsBoxed directContext owned state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetCellFact frame (declaration.fvarId :: kept) cell []
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) :=
  ResetCellsFact.constructorLet valueShape arguments_eq reference
    objectTypes reorder fresh holds
    (fun _ member => by
      rw [List.mem_singleton.mp member]
      exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨token, tokenKept, tokenRead⟩))
    boxed evaluation

/-- **A replacement with the same header and children at open reuse cells.** Replacing the object
at an address by an object with the same header and the same synchronous children keeps
`ResetCellsFact`, for every frame, list of owned locals, list of cells, pending values, state,
address and replacement, when the heap stays cascading (`cascade`): every synchronous heap edge
stays (`State.heapOwnedCountExcept`), the locals read the same values, the counts stay and every
present address stays present. -/
theorem ResetCellsFact.replaceObject {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cells : List CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    {address : CertiLean.Runtime.Address}
    {stored replacement : CertiLean.Runtime.HeapObject}
    (holds : ResetCellsFact frame owned cells pending state)
    (lookup : state.heap address = some stored)
    (header : replacement.header = stored.header)
    (children :
      replacement.payload.synchronousChildren? = stored.payload.synchronousChildren?)
    (cascade : (state.replaceObject address replacement).CascadeHeap) :
    ResetCellsFact frame owned cells pending (state.replaceObject address replacement) := by
  obtain ⟨covers, owners, exclusive, live, below, -, present⟩ := holds
  have reads : (state.replaceObject address replacement).read = state.read :=
    funext fun fvarId => CertiLean.Runtime.State.replaceObject_read _ _ _ fvarId
  have heapOther : ∀ other, other ≠ address →
      (state.replaceObject address replacement).heap other = state.heap other :=
    fun other different => CertiLean.Runtime.Heap.insert_other _ _ _ _ different
  have heapSelf : (state.replaceObject address replacement).heap address = some replacement :=
    CertiLean.Runtime.Heap.insert_self _ _ _
  have isSome : ∀ other, ((state.replaceObject address replacement).heap other).isSome =
      (state.heap other).isSome := by
    intro other
    by_cases same : other = address
    · simp only [same, heapSelf, lookup, Option.isSome_some]
    · rw [heapOther other same]
  have keepsPresent : ∀ child, CertiLean.Source.Ownership.Invariant.PresentValue state child →
      CertiLean.Source.Ownership.Invariant.PresentValue
        (state.replaceObject address replacement) child
    | .tagged _, _ => trivial
    | .heap other, presence => by
        show ((state.replaceObject address replacement).heap other).isSome
        rw [isSome]
        exact presence
    | .scalar _, presence => presence
  have edges : ∀ target,
      (state.replaceObject address replacement).heapOwnedCountExcept cells target =
        state.heapOwnedCountExcept cells target := fun target =>
    CertiLean.Runtime.Heap.ownedCountUpToExcept_congr_outside (fun source _ => by
      by_cases same : source = address
      · subst same
        simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.ownedContribution, CertiLean.Runtime.Heap.insert_self,
          lookup, CertiLean.Runtime.HeapObject.synchronousOwnedCount, children]
      · simp only [CertiLean.Runtime.State.replaceObject,
          CertiLean.Runtime.Heap.ownedContribution,
          CertiLean.Runtime.Heap.insert_other _ _ _ _ same]) state.next
  have sameObject : ∀ other found,
      (state.replaceObject address replacement).heap other = some found →
        ∃ previous, state.heap other = some previous ∧ found.header = previous.header := by
    intro other found foundLookup
    by_cases same : other = address
    · rw [same, heapSelf] at foundLookup
      cases foundLookup
      exact ⟨stored, by rw [same]; exact lookup, header⟩
    · rw [heapOther other same] at foundLookup
      exact ⟨found, foundLookup, rfl⟩
  refine ⟨?_, ?_, ?_, ?_,
    CertiLean.Runtime.State.replaceObject_heapBelowNext state address stored replacement below
      lookup, cascade, ?_⟩
  · rw [reads]
    intro other found references foundLookup count
    rw [edges]
    obtain ⟨previous, previousLookup, previousHeader⟩ := sameObject other found foundLookup
    rw [previousHeader] at count
    exact covers other previous references previousLookup count
  · rw [reads]
    intro cell member
    by_cases same : cell = address
    · obtain ⟨found, foundLookup, bound⟩ := owners cell member
      rw [same, lookup] at foundLookup
      cases foundLookup
      refine ⟨replacement, by rw [same]; exact heapSelf, fun references count => ?_⟩
      rw [header] at count
      exact bound references count
    · rw [heapOther cell same]
      exact owners cell member
  · intro cell member
    by_cases same : cell = address
    · obtain ⟨found, foundLookup, references⟩ := exclusive cell member
      rw [same, lookup] at foundLookup
      cases foundLookup
      refine ⟨replacement, by rw [same]; exact heapSelf, ?_⟩
      rw [header]
      exact references
    · rw [heapOther cell same]
      exact exclusive cell member
  · rw [reads]
    intro other member
    rw [isSome]
    exact live other member
  · intro holder found outside foundLookup
    by_cases same : holder = address
    · rw [same, heapSelf] at foundLookup
      cases foundLookup
      obtain ⟨items, itemsEq, presence⟩ :=
        present address stored (by rw [← same]; exact outside) lookup
      exact ⟨items, children.trans itemsEq,
        fun child member => keepsPresent child (presence child member)⟩
    · rw [heapOther holder same] at foundLookup
      obtain ⟨items, itemsEq, presence⟩ := present holder found outside foundLookup
      exact ⟨items, itemsEq, fun child member => keepsPresent child (presence child member)⟩

/-- A scalar store keeps `ResetCellsFact`, for every frame, list of owned locals, list of cells,
pending values, byte order, object, slot, value and pair of states: the stored object keeps its
header and its synchronous children (`ResetCellsFact.replaceObject`,
`State.CascadeHeap.scalarSet`). -/
theorem ResetCellsFact.scalarSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {byteOrder : CertiLean.Runtime.ByteOrder} {object value : CertiLean.Runtime.Value}
    {wordIndex offset : Nat} {type : Expr} {state later : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells pending state)
    (step :
      CertiLean.Runtime.ScalarSet byteOrder object wordIndex offset value type state later) :
    ResetCellsFact frame owned cells pending later := by
  have cascade := holds.cascade.scalarSet step
  cases step with
  | constructor lookup _ _ _ _ _ =>
      exact holds.replaceObject lookup
        (CertiLean.Runtime.HeapObject.withScalarBytes_header _ _ _)
        (CertiLean.Runtime.HeapObject.withScalarBytes_synchronousChildren? _ _ _) cascade

/-- A machine-word store keeps `ResetCellsFact`, for every frame, list of owned locals, list of
cells, pending values, object, index, value and pair of states: the stored object keeps its header
and its synchronous children (`ResetCellsFact.replaceObject`, `State.CascadeHeap.usizeSet`). -/
theorem ResetCellsFact.usizeSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {object value : CertiLean.Runtime.Value} {index : Nat}
    {state later : CertiLean.Runtime.State}
    (holds : ResetCellsFact frame owned cells pending state)
    (step : CertiLean.Runtime.USizeSet object index value state later) :
    ResetCellsFact frame owned cells pending later := by
  have cascade := holds.cascade.usizeSet step
  cases step with
  | constructor lookup _ _ _ =>
      exact holds.replaceObject lookup
        (CertiLean.Runtime.HeapObject.withUSizeField_header _ _ _)
        (CertiLean.Runtime.HeapObject.withUSizeField_synchronousChildren? _ _ _) cascade

/-- Two lists with equal images under `f` and `g` keep equal images on any two lists of equal
length whose zip is among the pairs of their zip. -/
private theorem map_eq_of_zip_subset {α β γ : Type} {f : α → γ} {g : β → γ} {as : List α}
    {bs : List β} (same : as.map f = bs.map g) {as' : List α} {bs' : List β}
    (lengths : as'.length = bs'.length) (sub : ∀ pair ∈ as'.zip bs', pair ∈ as.zip bs) :
    as'.map f = bs'.map g := by
  induction as' generalizing bs' with
  | nil =>
      cases bs' with
      | nil => rfl
      | cons _ _ => simp at lengths
  | cons a rest ih =>
      cases bs' with
      | nil => simp at lengths
      | cons b others =>
          rw [List.map_cons, List.map_cons, map_eq_of_mem_zip same (a, b) (sub (a, b) (by simp)),
            ih (by simpa using lengths) fun pair member =>
              sub pair (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ member)]

/-- Reordering the owned locals keeps `ResetReuseEntryHeldCells`, for every context, frame, pair of
lists of owned locals `held` and `held'` with the same members up to order, list of masked locals,
list of indices, size, token, flag, list of open cells and state: on both arms by
`ResetCellsFact.perm`, and on the slow arm by `ObjectLocalsBoxed.subset`. -/
theorem ResetReuseEntryHeldCells.perm {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held held' masked : List FVarId}
    {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address} {state : CertiLean.Runtime.State}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (reorder : held.Perm held') :
    ResetReuseEntryHeldCells context frame held' masked indices size token flag cells state := by
  rcases holds with ⟨cell, fields, flagRead, cellFact, rest⟩ | ⟨flagRead, covered, boxed⟩
  · exact Or.inl ⟨cell, fields, flagRead, cellFact.perm ((reorder.cons token).filterMap _), rest⟩
  · exact Or.inr ⟨flagRead, covered.perm (reorder.filterMap _),
      boxed.subset fun _ member => reorder.symm.subset member⟩

/-- **A constructor `let` among the owned locals of a reset block's body at open cells.** A
constructor `let y := ctor info xs` with a runtime field, whose arguments `xs` are the locals
`consumed` of object type taken out of the owned locals `held` (`held` is a reordering of
`consumed ++ kept`), keeps `ResetReuseEntryHeldCells` at the open reuse cells `cells` of enclosing
reset blocks with `y` owned in front of `kept`: the masked locals become `masked'` with the indices
`indices'` (pairs of `masked.zip indices`, `keptMasked`, of equal lengths when `masked` and
`indices` are), when `y` has a name that none of `kept`, `masked'`, `token` and `flag` has and a
frame value names each cell of `cells` (`named`), for every
frame, lists of locals, list of cells, typed state and evaluation. Both arms by
`ResetCellsFact.constructorLet` (on the fast arm at the cells `cell :: cells` with the token naming
the reuse cell `cell`, which lies below the next address, so its object is unchanged); the slow arm
also by `ObjectLocalsBoxed.write`. -/
theorem ResetReuseEntryHeldCells.constructorLet {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {held kept masked masked' consumed : List FVarId} {indices indices' : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : held.Perm (consumed ++ kept))
    (keptMasked : ∀ pair ∈ masked'.zip indices', pair ∈ masked.zip indices)
    (lengths : masked.length = indices.length → masked'.length = indices'.length)
    (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked', other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (entry : ResetReuseEntryHeldCells directContext frame held masked indices size token flag
      cells state)
    (typed : SourceStateTyped directContext state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetReuseEntryHeldCells directContext frame (declaration.fvarId :: kept) masked' indices'
      size token flag cells
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  have allocated : evaluatedState =
      (state.allocateConstructor info (consumed.filterMap state.read)).1 ∧
        value = .heap state.next := by
    have shaped := evaluation
    rw [valueShape] at shaped
    obtain ⟨values, argumentsEvaluation, rfl, rfl⟩ :=
      EvalLet.referenceConstructor_eq reference shaped
    rw [arguments_eq] at argumentsEvaluation
    obtain rfl := argumentsEvaluation.filterMap_read
    exact ⟨rfl, rfl⟩
  obtain ⟨stateEq, valueEq⟩ := allocated
  subst stateEq
  subst valueEq
  have reads : ∀ id : FVarId, id.name ≠ declaration.fvarId.name →
      ((Runtime.model primitives).write
        (state.allocateConstructor info (consumed.filterMap state.read)).1 declaration.fvarId
          (.heap state.next)).read id = state.read id := fun id ne =>
    (CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne).trans
      (CertiLean.Runtime.State.read_allocateConstructor _ _ _ _)
  rcases entry with ⟨cell, fields, flagRead, holds, tokenRead,
      ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar, length⟩ |
    ⟨flagRead, covered, boxed⟩
  · left
    have cellNe : cell ≠ state.next := Nat.ne_of_lt (holds.below _ _ lookup)
    have cellFact := ResetCellsFact.constructorLet valueShape arguments_eq reference objectTypes
      ((reorder.cons token).trans List.perm_middle.symm)
      (fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact tokenFresh
        · exact fresh other member)
      holds
      (fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact List.mem_append_left _
            (List.mem_filterMap.mpr ⟨token, List.mem_cons.mpr (Or.inl rfl), tokenRead⟩)
        · exact List.mem_append_right _ (named other member))
      typed.objectLocalsBoxed evaluation
    have moved : (declaration.fvarId :: token :: kept).Perm (token :: declaration.fvarId :: kept) :=
      List.Perm.swap token declaration.fvarId _
    refine ⟨cell, fields, (reads flag flagFresh).trans flagRead, cellFact.perm (moved.filterMap _),
      (reads token tokenFresh).trans tokenRead,
      ⟨object, usizeFields, scalarBytes,
        (CertiLean.Runtime.State.allocate_preserves_lookup state _ cell cellNe).trans lookup,
        payload⟩, ?_, nonScalar, length⟩
    exact (List.map_congr_left fun other member => reads other (maskedFresh other member)).trans
      (map_eq_of_zip_subset maskedReads
        (lengths (by simpa only [List.length_map] using congrArg List.length maskedReads))
        keptMasked)
  · right
    have moved := ResetCellsFact.constructorLet valueShape arguments_eq reference objectTypes
      reorder fresh covered (fun other member => List.mem_append_right _ (named other member))
      boxed evaluation
    refine ⟨(reads flag flagFresh).trans flagRead, moved, ?_⟩
    have allocated : ObjectLocalsBoxed directContext held
        (state.allocateConstructor info (consumed.filterMap state.read)).1 :=
      boxed.of_read fun id => CertiLean.Runtime.State.read_allocateConstructor _ _ _ _
    have written := allocated.write (localId := declaration.fvarId) (value := .heap state.next)
      fun same _ => by cases same
    refine written.subset fun id member => ?_
    rcases List.mem_cons.mp member with same | inKept
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons_of_mem _ (reorder.symm.subset (List.mem_append_right _ inKept))

/-- **A constructor `let` at the entry of a reset block's body.** A constructor `let y := ctor info
xs` with a runtime field, whose arguments `xs` are the locals `consumed` of object type among
`masked ++ owned`, keeps `ResetReuseEntry` with `y` an owned local: the masked locals become
`masked'` with the indices `indices'` (pairs of `masked.zip indices`, `keptMasked`), the other owned
locals `owned'`, when `y` has a name that none of `masked' ++ owned'`, `token` and `flag` has, for
every frame, typed state and evaluation: the case of no open cell of
`ResetReuseEntryHeldCells.constructorLet` at the owned locals `masked ++ owned`. -/
theorem ResetReuseEntry.constructorLet {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned masked owned' masked' consumed : List FVarId} {indices indices' : List Nat}
    {size : Nat} {token flag : FVarId}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    (valueShape : declaration.value = .ctor info arguments)
    (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (objectTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (reorder : (masked ++ owned).Perm (consumed ++ (masked' ++ owned')))
    (keptMasked : ∀ pair ∈ masked'.zip indices', pair ∈ masked.zip indices)
    (lengths : masked'.length = indices'.length)
    (fresh : ∀ other ∈ masked' ++ owned', other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (entry : ResetReuseEntry directContext frame owned masked indices size token flag state)
    (typed : SourceStateTyped directContext state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetReuseEntry directContext frame (declaration.fvarId :: owned') masked' indices' size
      token flag ((Runtime.model primitives).write evaluatedState declaration.fvarId value) :=
  id <|
    ((ResetReuseEntryHeldCells.constructorLet valueShape arguments_eq reference objectTypes reorder
      keptMasked (fun _ => lengths) fresh
      (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh flagFresh
      (fun _ member => absurd member List.not_mem_nil)
      entry typed evaluation).perm List.perm_middle.symm)

/-- Writing a local whose name no owned local has, with a value that is not a heap reference, keeps
the fast-arm fact with the local owned in front, for every frame, list of owned locals, cell,
pending fields, state and value: `ResetCellsFact.writeOwned` at `[cell]`. -/
theorem ResetCellFact.writeOwned {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame owned cell pending state)
    (fresh : ∀ other ∈ owned, other.name ≠ localId.name)
    (unheaped : ∀ address, value ≠ .heap address) :
    ResetCellFact frame (localId :: owned) cell pending (state.write localId value) :=
  ResetCellsFact.writeOwned (holds := holds) fresh unheaped

/-- Writing a local whose name none of `held`, `masked`, `token` and `flag` has, with a value that
is no heap reference and no unboxed scalar when the local has an object type (`valueBoxed`), keeps
`ResetReuseEntryHeldCells` with the local owned in front of `held`, for every context, frame, lists
of locals and indices, size, token, flag, list of open cells, state and value: on both arms by
`ResetCellsFact.writeOwned` (on the fast arm the reuse cell and the reads of `masked` stay), and on
the slow arm by `ObjectLocalsBoxed.write`. -/
theorem ResetReuseEntryHeldCells.writeOwned {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag localId : FVarId} {cells : List CertiLean.Runtime.Address}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds :
      ResetReuseEntryHeldCells context frame held masked indices size token flag cells state)
    (fresh : ∀ other ∈ held, other.name ≠ localId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ localId.name)
    (tokenFresh : token.name ≠ localId.name) (flagFresh : flag.name ≠ localId.name)
    (unheaped : ∀ address, value ≠ .heap address)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      value = .scalar scalar → context.localType localId = some type →
        Direct.isObjectType type = false) :
    ResetReuseEntryHeldCells context frame (localId :: held) masked indices size token flag cells
      (state.write localId value) := by
  have reads : ∀ id : FVarId, id.name ≠ localId.name →
      (state.write localId value).read id = state.read id := fun id ne =>
    CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ ne
  rcases holds with ⟨cell, fields, flagRead, cellFact, tokenRead, stored, maskedReads, nonScalar,
      length⟩ |
    ⟨flagRead, covered, boxed⟩
  · left
    have written := cellFact.writeOwned (localId := localId) (value := value)
      (fun other member => by
        rcases List.mem_cons.mp member with rfl | member
        · exact tokenFresh
        · exact fresh other member)
      unheaped
    refine ⟨cell, fields, (reads flag flagFresh).trans flagRead,
      written.perm ((List.Perm.swap token localId held).filterMap _),
      (reads token tokenFresh).trans tokenRead, stored, ?_, nonScalar, length⟩
    exact (List.map_congr_left fun other member =>
      reads other (maskedFresh other member)).trans maskedReads
  · right
    exact ⟨(reads flag flagFresh).trans flagRead,
      covered.writeOwned (localId := localId) (value := value) fresh unheaped,
      boxed.write (localId := localId) (value := value) valueBoxed⟩

/-- Writing a local whose name none of `masked ++ owned`, `token` and `flag` has, with a value that
is no heap reference and no unboxed scalar when the local has an object type (`valueBoxed`), keeps
`ResetReuseEntry` with the local owned in front of the other owned locals, for every context, frame,
lists of locals, indices, size of the reuse cell, state and value: the case of no open cell of
`ResetReuseEntryHeldCells.writeOwned` at the owned locals `masked ++ owned`. -/
theorem ResetReuseEntry.writeOwned {directContext : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {owned masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag localId : FVarId} {state : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (entry : ResetReuseEntry directContext frame owned masked indices size token flag state)
    (fresh : ∀ other ∈ masked ++ owned, other.name ≠ localId.name)
    (tokenFresh : token.name ≠ localId.name) (flagFresh : flag.name ≠ localId.name)
    (unheaped : ∀ address, value ≠ .heap address)
    (valueBoxed : ∀ {scalar : CertiLean.Runtime.Scalar} {type : Expr},
      value = .scalar scalar → directContext.localType localId = some type →
        Direct.isObjectType type = false) :
    ResetReuseEntry directContext frame (localId :: owned) masked indices size token flag
      (state.write localId value) :=
  id <|
    ((ResetReuseEntryHeldCells.writeOwned entry fresh
      (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh flagFresh
      unheaped valueBoxed).perm List.perm_middle.symm)

/-- **A literal `let` at the entry of a reset block's body at open cells.** A `let y := n` of a
`Nat` literal below `UInt32.size` keeps `ResetReuseEntryHeldCells` at the open reuse cells `cells`
of enclosing reset blocks with `y` an owned local after the masked locals, when `y` has a name that
none of `masked ++ owned`, `token` and `flag` has, the literal step of the primitives is the concrete
relation, for every frame, masked and owned locals, indices, size of the reuse cell, list of cells
and evaluation: the `let` keeps the state and binds the tagged value of `n`
(`naturalImmediateSourceResult`), a value that is no heap reference and no unboxed scalar
(`ResetReuseEntryHeldCells.writeOwned`). -/
theorem ResetReuseEntryHeldCells.naturalLet {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned masked : List FVarId} {indices : List Nat} {size : Nat} {token flag : FVarId}
    {cells : List CertiLean.Runtime.Address}
    {declaration : LetDecl .impure} {literal : Nat}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (valueShape : declaration.value = .lit (.nat literal)) (range : literal < UInt32.size)
    (fresh : ∀ other ∈ masked ++ owned, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (entry : ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices size
      token flag cells state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetReuseEntryHeldCells directContext frame (masked ++ declaration.fvarId :: owned) masked
      indices size token flag cells
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  have small : literal < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
    rw [CertiLean.Runtime.smallNatBound_lean64]
    exact Nat.lt_trans range (by decide)
  rw [valueShape] at evaluation
  obtain ⟨stateEq, rfl⟩ := naturalImmediateSourceResult literalRefinement small evaluation
  rw [stateEq]
  refine ResetReuseEntryHeldCells.perm ?_ List.perm_middle.symm
  exact entry.writeOwned fresh (fun other member => fresh other (List.mem_append_left _ member))
    tokenFresh flagFresh nofun fun same _ => by cases same

/-- **A literal `let` at the entry of a reset block's body.** A `let y := n` of a `Nat` literal
below `UInt32.size` keeps `ResetReuseEntry` with `y` an owned local in front of the other owned
locals, when `y` has a name that none of `masked ++ owned`, `token` and `flag` has, the literal step
of the primitives is the concrete relation, for every frame, masked and owned locals, indices, size
of the reuse cell and evaluation: the `let` keeps the state and binds the tagged value of `n`
(`naturalImmediateSourceResult`), a value that is no heap reference and no unboxed scalar
(`ResetReuseEntry.writeOwned`). -/
theorem ResetReuseEntry.naturalLet {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned masked : List FVarId} {indices : List Nat} {size : Nat} {token flag : FVarId}
    {declaration : LetDecl .impure} {literal : Nat}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (valueShape : declaration.value = .lit (.nat literal)) (range : literal < UInt32.size)
    (fresh : ∀ other ∈ masked ++ owned, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (entry : ResetReuseEntry directContext frame owned masked indices size token flag state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetReuseEntry directContext frame (declaration.fvarId :: owned) masked indices size
      token flag ((Runtime.model primitives).write evaluatedState declaration.fvarId value) :=
  id <|
    (ResetReuseEntryHeldCells.naturalLet literalRefinement valueShape range fresh tokenFresh
      flagFresh entry evaluation)

/-- `ResetLets context token flag lets masked indices owned masked' indices' owned'`: the
constructor and literal `let`s `lets` at the entry of the body of a `resetjp` join point with the
parameters `token` and `flag`, from the masked locals `masked` (with the field indices `indices`)
and the owned locals `owned` to `masked'`, `indices'` and `owned'`. Each constructor `let` meets the
premises of `ResetReuseEntry.constructorLet`, each literal `let` (`natural`) binds a `Nat` literal
below `UInt32.size` at an object type to a fresh local (the premises of
`ResetReuseEntry.naturalLet`), each scalar literal `let` (`scalar`) binds an unboxed scalar literal
(`uint8` to `usize`) to a fresh local of no object type, each boxed scalar `let` (`boxed`) binds a
value that lowers to `lean_box(index)` with `index < 2 ^ 31` (`Clight1.BoxedScalarValue`: `◾` or a
constructor without runtime fields) at an object type to a fresh local, and the next ones start
from its lists, with its local owned. -/
inductive ResetLets (context : Direct.Context) (token flag : FVarId) :
    List (LetDecl .impure) → List FVarId → List Nat → List FVarId → List FVarId → List Nat →
      List FVarId → Prop
  | nil {masked : List FVarId} {indices : List Nat} {owned : List FVarId} :
      ResetLets context token flag [] masked indices owned masked indices owned
  | cons {declaration : LetDecl .impure} {lets : List (LetDecl .impure)}
      {masked owned consumed masked₁ owned₁ masked' owned' : List FVarId}
      {indices indices₁ indices' : List Nat} {info : CtorInfo} {arguments : Array (Arg .impure)}
      (valueShape : declaration.value = .ctor info arguments)
      (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (objectTypes :
        ∀ id ∈ consumed, ∃ type, context.localType id = some type ∧
          Direct.isObjectType type = true)
      (reorder : (masked ++ owned).Perm (consumed ++ (masked₁ ++ owned₁)))
      (keptMasked : ∀ pair ∈ masked₁.zip indices₁, pair ∈ masked.zip indices)
      (lengths : masked₁.length = indices₁.length)
      (fresh : ∀ other ∈ masked₁ ++ owned₁, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (rest : ResetLets context token flag lets masked₁ indices₁ (declaration.fvarId :: owned₁)
        masked' indices' owned') :
      ResetLets context token flag (declaration :: lets) masked indices owned masked' indices'
        owned'
  | natural {declaration : LetDecl .impure} {lets : List (LetDecl .impure)}
      {masked owned masked' owned' : List FVarId} {indices indices' : List Nat} {literal : Nat}
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ masked ++ owned, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (rest : ResetLets context token flag lets masked indices (declaration.fvarId :: owned)
        masked' indices' owned') :
      ResetLets context token flag (declaration :: lets) masked indices owned masked' indices'
        owned'
  | scalar {declaration : LetDecl .impure} {lets : List (LetDecl .impure)}
      {masked owned masked' owned' : List FVarId} {indices indices' : List Nat}
      {literal : LitValue}
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (localScalar : ScalarLocal context declaration.fvarId)
      (fresh : ∀ other ∈ masked ++ owned, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (rest : ResetLets context token flag lets masked indices (declaration.fvarId :: owned)
        masked' indices' owned') :
      ResetLets context token flag (declaration :: lets) masked indices owned masked' indices'
        owned'
  | boxed {declaration : LetDecl .impure} {lets : List (LetDecl .impure)}
      {masked owned masked' owned' : List FVarId} {indices indices' : List Nat} {index : Nat}
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ masked ++ owned, other.name ≠ declaration.fvarId.name)
      (tokenFresh : token.name ≠ declaration.fvarId.name)
      (flagFresh : flag.name ≠ declaration.fvarId.name)
      (rest : ResetLets context token flag lets masked indices (declaration.fvarId :: owned)
        masked' indices' owned') :
      ResetLets context token flag (declaration :: lets) masked indices owned masked' indices'
        owned'

/-- `ResetLiterals primitives runtimeHeader lets`: when one of the `let`s `lets` binds a literal,
the literal step of `primitives` is the concrete relation and `runtimeHeader` has the
literal boundary of the emitted natural literals; when one binds a value that lowers to
`lean_box(index)` (`Clight1.BoxedScalarValue`), the literal step of `primitives` is the concrete
relation. It holds at every list of `let`s of constructors with a runtime field
(`ResetLiterals.of_ctor`). -/
def ResetLiterals (primitives : Runtime.Primitives) (runtimeHeader : Program.HeaderBoundary)
    (lets : List (LetDecl .impure)) : Prop :=
  ∀ declaration ∈ lets,
    (∀ literal, declaration.value = .lit literal →
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          runtimeHeader)) ∧
    ∀ index, Clight1.BoxedScalarValue index declaration.value →
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64

/-- `ResetLiterals` holds at every list of `let`s of constructors with a runtime field, for every
primitives and header. -/
theorem ResetLiterals.of_ctor {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary} {lets : List (LetDecl .impure)}
    (ctors : ∀ declaration ∈ lets, ∃ info arguments, declaration.value = .ctor info arguments ∧
      ¬(info.size = 0 && info.usize = 0 && info.ssize = 0)) :
    ResetLiterals primitives runtimeHeader lets := by
  intro declaration member
  obtain ⟨info, arguments, ctor, reference⟩ := ctors declaration member
  rw [ctor]
  refine ⟨fun _ shape => (by cases shape), fun _ boxed => ?_⟩
  cases boxed with
  | constructor scalar => simp [scalar.1, scalar.2.1, scalar.2.2] at reference

/-- `ResetLiterals` holds at every list of `let`s when the literal step of `primitives` is the
concrete relation and `runtimeHeader` has the literal boundary, for every primitives and header. -/
theorem ResetLiterals.of_refinement {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary} {lets : List (LetDecl .impure)}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (literalHeader :
      Nonempty (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
        runtimeHeader)) :
    ResetLiterals primitives runtimeHeader lets :=
  fun _ _ => ⟨fun _ _ => ⟨literalRefinement, literalHeader⟩, fun _ _ => literalRefinement⟩

/-- A counted local stays counted after a write of another counted local: the write changes no
object and only the read of the written local. -/
theorem _root_.CertiLean.Runtime.State.CountedAt.write {state : CertiLean.Runtime.State}
    {fvarId written : FVarId} {value : CertiLean.Runtime.Value}
    (counted : state.CountedAt fvarId)
    (writtenCounted : (state.write written value).CountedAt written) :
    (state.write written value).CountedAt fvarId := by
  intro address read object lookup
  rw [CertiLean.Runtime.State.read_write] at read
  split at read
  · exact writtenCounted address
      (by rw [CertiLean.Runtime.State.read_write, if_pos rfl]; exact read) object lookup
  · exact counted address read object lookup

/-- A local written with a value that is no heap reference is counted. -/
theorem _root_.CertiLean.Runtime.State.CountedAt.write_unheaped
    {state : CertiLean.Runtime.State} {written : FVarId} {value : CertiLean.Runtime.Value}
    (unheaped : ∀ address, value ≠ .heap address) :
    (state.write written value).CountedAt written := by
  intro address read
  rw [CertiLean.Runtime.State.read_write, if_pos rfl] at read
  exact absurd (Option.some.inj read) (unheaped address)

/-- After a write of a counted local, the written local and every counted local before it are
counted. -/
theorem _root_.CertiLean.Runtime.State.CountedAt.cons_write {state : CertiLean.Runtime.State}
    {written : FVarId} {value : CertiLean.Runtime.Value} {made : List FVarId}
    (counted : ∀ id ∈ made, state.CountedAt id)
    (writtenCounted : (state.write written value).CountedAt written) :
    ∀ id ∈ written :: made, (state.write written value).CountedAt id := by
  intro id member
  rcases List.mem_cons.mp member with rfl | member
  · exact writtenCounted
  · exact (counted id member).write writtenCounted

/-- A constructor `let` with a runtime field keeps every counted local counted and its local
reads the new object, which is counted, for every primitives, declaration and evaluation. -/
theorem ResetLets.countedAt_constructorLet {primitives : Runtime.Primitives}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    {made : List FVarId}
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (counted : ∀ id ∈ made, state.CountedAt id)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ∀ id ∈ declaration.fvarId :: made,
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value).CountedAt id := by
  have allocated := (LocalCount.constructorLet valueShape reference evaluation).countedAt
  rw [valueShape] at evaluation
  obtain ⟨values, -, allocation⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  exact CertiLean.Runtime.State.CountedAt.cons_write
    (fun id member => (counted id member).keep allocation.keepsCounted) allocated

/-- A `let` of a `Nat` literal below `UInt32.size` keeps every counted local counted and its local
reads no heap object, for every primitives with the concrete literal step. -/
theorem ResetLets.countedAt_naturalLet {primitives : Runtime.Primitives}
    {declaration : LetDecl .impure} {literal : Nat}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    {made : List FVarId}
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (valueShape : declaration.value = .lit (.nat literal)) (range : literal < UInt32.size)
    (counted : ∀ id ∈ made, state.CountedAt id)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ∀ id ∈ declaration.fvarId :: made,
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value).CountedAt id := by
  have small : literal < CertiLean.Runtime.smallNatBound RuntimeLimits.lean64 := by
    rw [CertiLean.Runtime.smallNatBound_lean64]
    exact Nat.lt_trans range (by decide)
  rw [valueShape] at evaluation
  obtain ⟨stateEq, rfl⟩ := naturalImmediateSourceResult literalRefinement small evaluation
  rw [stateEq]
  exact CertiLean.Runtime.State.CountedAt.cons_write counted
    (CertiLean.Runtime.State.CountedAt.write_unheaped nofun)

end CertiLean.CompCert.V318.Concrete.Runtime
