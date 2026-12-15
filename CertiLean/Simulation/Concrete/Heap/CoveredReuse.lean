/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ResetJoin
import CertiLean.Simulation.Concrete.Heap.RunReuse

/-!
# The covered run of a `resetjp` block whose body is a reuse switch

Lean's reset and reuse expansion of an owned discriminant `x` declares the join point
`jp resetjp t f := (jp reusejp z := body; cases f ...)` and continues with the switch
`let c := isShared x; cases c` that `Source.Ownership.resetSwitchOf?` reads. The fast arm
`(let u := oproj[i] x; dec u)*; jmp resetjp x c` releases the fields at the indices of `released`
and passes the cell of `x` as the token `t`; the slow arm `(inc y)*; dec x; jmp resetjp ◾ c`
increments the locals `masked` that hold the other fields and passes the erased value. In the body
of `resetjp`, the switch `cases f` that `Source.Ownership.reuseSwitchOf?` reads either stores into
the token cell (`f = 0`) or allocates a new constructor (`f = 1`), and both arms jump to `reusejp`.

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
  `masked` whose values are the fields of the reuse cell at `indices`; `ResetReuseEntry.held`:
  `ResetReuseEntry` is `ResetReuseEntryHeld` at `masked ++ owned`.
* `ResetReuseEntryHeldCells`: `ResetReuseEntryHeld` while the reuse cells `cells` of enclosing
  reset blocks stay open (`ResetCellsFact`); `ResetReuseEntryHeld` is its abbreviation at no open
  cell.
* `ResetReuseEntryHeldCells.constructorLet`: a constructor `let` of owned locals of object type at
  the entry of the body of `resetjp` keeps `ResetReuseEntryHeldCells` at the open reuse cells of
  enclosing reset blocks, each named by a frame value, with the new local owned (on the fast arm
  the reuse cell keeps its object and no count gains its edges); `ResetReuseEntry.constructorLet`
  is its case at no open cell. `ResetCellsFact.allocateConstructor` and
  `ResetCellsFact.constructorLet` are the steps at several open reuse cells, each named by the
  value of an owned local that stays or by a frame value; the lemmas at one cell are their cases
  `[cell]`.
* `ResetReuseEntryHeldCells.naturalLet`: a `let` of a `Nat` literal below `UInt32.size` at the
  entry of the body of `resetjp` keeps `ResetReuseEntryHeldCells`, with the new local owned (by
  `ResetReuseEntryHeldCells.writeOwned`: the literal is a tagged value, which owns no count);
  `ResetReuseEntry.naturalLet` is its case at no open cell. `ResetReuseEntryHeldCells.perm`
  reorders the owned locals.
* `ResetLets`: a list of such constructor and literal `let`s, with the lists of masked and owned
  locals after each; `LocatedEntryRelation.countedResetLetsCellsRecursive` runs them under the
  counted simulation at open cells, at the literal premises `ResetLiterals` when one of them binds
  a literal; `LocatedEntryRelation.countedResetLetsRecursive` is its case at no open cell.
* `ResetCellsFact.replaceObject`: replacing an object by one with the same header and the same
  synchronous children keeps `ResetCellsFact`; `ResetCellsFact.scalarSet` and
  `ResetCellsFact.usizeSet` are its cases at the scalar and machine-word stores.
* `ResetCellsFact.constructorAway`: a constructor `let` with a runtime field changes no read of a
  local and no object at an open reuse cell, and its value is the next address.
* `LocatedEntryRelation.countedHeldReuseJoinKeptRecursive`: the reuse block
  `jp reusejp z := body; cases f ...` has a counted simulation at `ResetReuseEntryHeldCells` of
  the owned locals `held` and the open reuse cells `cells` of enclosing reset blocks, each named by
  a frame value, and a fact `keep` of the enclosing blocks that the steps of the reuse arms keep,
  from `headroom`, when the body of `reusejp` has one at `ResetCellsFact frame (z :: rest) cells []`
  and a fact `bodyKeep` that the write of a heap value to `z` gives from `keep`;
  `LocatedEntryRelation.countedHeldReuseJoinRecursive` is its case at no open cell and the facts
  `True`, at `ResetReuseEntryHeld` and `CoveredFact frame (z :: rest)`.

The run of the whole block, from the reset switch to the body of `resetjp`, is in
`CertiLean.Simulation.Concrete.Heap.CoveredResetEntry`.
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
private theorem map_eq_of_mem_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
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
private theorem evalArgs_single {rt : RuntimeModel} {state : rt.State} {y : FVarId}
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

/-- `ResetReuseEntry context frame owned masked indices size token flag state`: the fact at the
entry of the body of a `resetjp` join point with the parameters `token` and `flag`. After the fast
arm (`flag` reads `0`): the fast-arm fact with no pending field at the owned locals
`token :: (masked ++ owned)`, `token` reads the reuse cell, which holds a constructor with `size`
object fields, none an unboxed scalar, whose fields at `indices` are the values of the locals
`masked`. After the slow arm (`flag` reads `1`): the covered fact of `masked ++ owned`, none of
which holds an unboxed scalar at an object type (`ObjectLocalsBoxed`). -/
def ResetReuseEntry (context : Direct.Context) (frame : List CertiLean.Runtime.Value)
    (owned masked : List FVarId) (indices : List Nat) (size : Nat) (token flag : FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  (∃ (cell : CertiLean.Runtime.Address) (fields : List CertiLean.Runtime.Value),
    state.read flag = some (.scalar (.uint8 0)) ∧
    ResetCellFact frame (token :: (masked ++ owned)) cell [] state ∧
    state.read token = some (.heap cell) ∧
    (∃ object usizeFields scalarBytes, state.heap cell = some object ∧
      object.payload = .constructor fields usizeFields scalarBytes) ∧
    masked.map state.read = indices.map (fun index => fields[index]?) ∧
    (∀ value ∈ fields, ∀ scalar, value ≠ .scalar scalar) ∧ fields.length = size) ∨
  (state.read flag = some (.scalar (.uint8 1)) ∧ CoveredFact frame (masked ++ owned) state ∧
    ObjectLocalsBoxed context (masked ++ owned) state)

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

/-- `ResetReuseEntry` at the owned locals `owned` and the field locals `masked` is
`ResetReuseEntryHeld` at the owned locals `masked ++ owned`, for every context, frame, list of
indices, size, token, flag and state. -/
theorem ResetReuseEntry.held {context : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned masked : List FVarId} {indices : List Nat} {size : Nat} {token flag : FVarId}
    {state : CertiLean.Runtime.State} :
    ResetReuseEntry context frame owned masked indices size token flag state ↔
      ResetReuseEntryHeld context frame (masked ++ owned) masked indices size token flag state := by
  unfold ResetReuseEntry ResetReuseEntryHeld ResetReuseEntryHeldCells
  rw [ResetCellsFact.nil_iff]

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

/-- **A constructor on the fast arms of nested reset blocks.** Allocating a constructor whose object
fields are the values of the owned locals `consumed`, tagged values or present objects, and binding
it to a new local `resultId` keeps `ResetCellsFact` at the open reuse cells `cells` with no pending
field, with `resultId` in the place of `consumed`, when the value of an owned local that stays or a
frame value names each cell (`named`), for every frame, split of the owned locals, list of cells
and state:
`State.CoversExcept.allocateConstructor` at the cells, since `next` is not a cell
(`State.CellsOwnedBy.next_not_mem`), no root names `next` (`live`, `below`) and no object outside
the cells has an edge into `next` (`present`); the values that name the cells still own them. -/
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
        (.heap state.next)) := by
  have nextOut : state.next ∉ cells := holds.owners.next_not_mem holds.below
  have cellNe : ∀ cell ∈ cells, cell ≠ state.next := fun _ member same =>
    nextOut (same ▸ member)
  have others : ∀ address, address ≠ state.next →
      (state.allocateConstructor info (consumed.filterMap state.read)).1.heap address =
        state.heap address := fun address same =>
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
  have moved := CertiLean.Runtime.State.CoversExcept.allocateConstructor (info := info) covers
    nextOut (CertiLean.Runtime.ownedAddressCount_eq_zero notNext)
    (heapOwnedCountExcept_next_of_present holds.below holds.present)
  have head : ((state.allocateConstructor info (consumed.filterMap state.read)).1.write resultId
      (.heap state.next)).read resultId = some (.heap state.next) := by
    rw [CertiLean.Runtime.State.read_write]
    simp
  have values : (resultId :: kept).filterMap
      ((state.allocateConstructor info (consumed.filterMap state.read)).1.write resultId
        (.heap state.next)).read =
      .heap state.next :: kept.filterMap state.read := by
    rw [List.filterMap_cons, head,
      CertiLean.Source.Ownership.Invariant.filterMap_read_write fresh]
    rfl
  have grown : ∀ address, (state.heap address).isSome →
      (((state.allocateConstructor info (consumed.filterMap state.read)).1.write resultId
        (.heap state.next)).heap address).isSome :=
    fun _ found => state.allocateConstructor_isSome info _ found
  refine ⟨?_, ?_, fun cell member => ?_, ?_, ?_, ?_, ?_⟩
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
      show ((state.allocateConstructor info (consumed.filterMap state.read)).1.heap
        state.next).isSome = true
      rw [CertiLean.Runtime.State.allocateConstructor_lookup]
      rfl
    · refine grown address (holds.live address ?_)
      rw [List.filterMap_append, List.append_assoc]
      exact List.mem_append_right _ rest
  · exact (state.allocate_heapBelowNext _ holds.below).write _ _
  · exact (holds.cascade.allocateConstructor info _).write _ _
  · intro holder object outside lookup
    by_cases same : holder = state.next
    · subst same
      have found : (state.allocateConstructor info (consumed.filterMap state.read)).1.heap
          state.next = some object := lookup
      rw [CertiLean.Runtime.State.allocateConstructor_lookup] at found
      cases found
      exact ⟨consumed.filterMap state.read, rfl, fun value member =>
        (fieldsPresent value member).mono grown⟩
    · have old : state.heap holder = some object := (others holder same).symm.trans lookup
      obtain ⟨children, synchronous, presence⟩ := holds.present holder object outside old
      exact ⟨children, synchronous, fun value member => (presence value member).mono grown⟩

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
  obtain ⟨values, argumentsEvaluation, allocation⟩ :=
    (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  rw [arguments_eq] at argumentsEvaluation
  have values_eq := filterMap_read_of_evalArgs argumentsEvaluation
  have allocated :
      state.allocateConstructor info (consumed.filterMap state.read) = (evaluatedState, value) := by
    rw [← values_eq]
    exact CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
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
  have result := split.allocateConstructor named present info fresh
  have value_eq : value = .heap state.next := (congrArg Prod.snd allocated).symm
  subst value_eq
  rw [allocated] at result
  exact result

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

/-- **A constructor `let` at the entry of a reset block's body at open cells.** A constructor `let
y := ctor info xs` with a runtime field, whose arguments `xs` are the locals `consumed` of object
type among `masked ++ owned`, keeps `ResetReuseEntryHeldCells` at the open reuse cells `cells` of
enclosing reset blocks with `y` an owned local: the masked locals become `masked'` with the indices
`indices'` (pairs of `masked.zip indices`, `keptMasked`), the other owned locals `owned'`, when `y`
has a name that none of `masked' ++ owned'`, `token` and `flag` has and a frame value names each
cell of `cells` (`named`), for every frame, list of cells, typed state and evaluation. Both arms by
`ResetCellsFact.constructorLet` (on the fast arm at the cells `cell :: cells` with the token naming
the reuse cell `cell`, which lies below the next address, so its object is unchanged); the slow arm
also by `ObjectLocalsBoxed.write`. -/
theorem ResetReuseEntryHeldCells.constructorLet {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {frame : List CertiLean.Runtime.Value}
    {owned masked owned' masked' consumed : List FVarId} {indices indices' : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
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
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (entry : ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices size
      token flag cells state)
    (typed : SourceStateTyped directContext state)
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    ResetReuseEntryHeldCells directContext frame (masked' ++ declaration.fvarId :: owned') masked'
      indices' size token flag cells
      ((Runtime.model primitives).write evaluatedState declaration.fvarId value) := by
  have allocated : evaluatedState =
      (state.allocateConstructor info (consumed.filterMap state.read)).1 ∧
        value = .heap state.next := by
    have shaped := evaluation
    rw [valueShape] at shaped
    obtain ⟨values, argumentsEvaluation, allocation⟩ :=
      (EvalLet.constructor_iff _ _ _ _ _ _ _).mp shaped
    rw [arguments_eq] at argumentsEvaluation
    have values_eq := filterMap_read_of_evalArgs argumentsEvaluation
    have pair :
        state.allocateConstructor info (consumed.filterMap state.read) =
          (evaluatedState, value) := by
      rw [← values_eq]
      exact CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
    exact ⟨(congrArg Prod.fst pair).symm, (congrArg Prod.snd pair).symm⟩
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
    have kept := ResetCellsFact.constructorLet valueShape arguments_eq reference objectTypes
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
    have moved : (declaration.fvarId :: token :: (masked' ++ owned')).Perm
        (token :: (masked' ++ declaration.fvarId :: owned')) :=
      (List.Perm.swap token declaration.fvarId _).trans (List.perm_middle.symm.cons token)
    refine ⟨cell, fields, (reads flag flagFresh).trans flagRead, kept.perm (moved.filterMap _),
      (reads token tokenFresh).trans tokenRead,
      ⟨object, usizeFields, scalarBytes,
        (CertiLean.Runtime.State.allocate_preserves_lookup state _ cell cellNe).trans lookup,
        payload⟩, ?_, nonScalar, length⟩
    exact (List.map_congr_left fun other member =>
      reads other (fresh other (List.mem_append_left _ member))).trans
        (map_eq_of_zip_subset maskedReads lengths keptMasked)
  · right
    have moved := ResetCellsFact.constructorLet valueShape arguments_eq reference objectTypes
      reorder fresh covered (fun other member => List.mem_append_right _ (named other member))
      boxed evaluation
    refine ⟨(reads flag flagFresh).trans flagRead, moved.perm (List.perm_middle.symm.filterMap _),
      ?_⟩
    have allocated : ObjectLocalsBoxed directContext (masked ++ owned)
        (state.allocateConstructor info (consumed.filterMap state.read)).1 :=
      boxed.of_read fun id => CertiLean.Runtime.State.read_allocateConstructor _ _ _ _
    have written := allocated.write (localId := declaration.fvarId) (value := .heap state.next)
      fun same _ => by cases same
    refine written.subset fun id member => ?_
    rcases List.mem_append.mp member with inMasked | inRest
    · exact List.mem_cons_of_mem _
        (reorder.symm.subset (List.mem_append_right _ (List.mem_append_left _ inMasked)))
    · rcases List.mem_cons.mp inRest with same | inOwned
      · exact List.mem_cons.mpr (Or.inl same)
      · exact List.mem_cons_of_mem _
          (reorder.symm.subset (List.mem_append_right _ (List.mem_append_right _ inOwned)))

/-- **A constructor `let` at the entry of a reset block's body.** A constructor `let y := ctor info
xs` with a runtime field, whose arguments `xs` are the locals `consumed` of object type among
`masked ++ owned`, keeps `ResetReuseEntry` with `y` an owned local: the masked locals become
`masked'` with the indices `indices'` (pairs of `masked.zip indices`, `keptMasked`), the other owned
locals `owned'`, when `y` has a name that none of `masked' ++ owned'`, `token` and `flag` has, for
every frame, typed state and evaluation: the case of no open cell of
`ResetReuseEntryHeldCells.constructorLet` at the owned locals `masked ++ owned`
(`ResetReuseEntry.held`). -/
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
  ResetReuseEntry.held.mpr
    (ResetReuseEntryHeldCells.constructorLet valueShape arguments_eq reference objectTypes reorder
      keptMasked lengths fresh tokenFresh flagFresh (fun _ member => absurd member List.not_mem_nil)
      (ResetReuseEntry.held.mp entry) typed evaluation)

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
`ResetReuseEntryHeldCells.writeOwned` at the owned locals `masked ++ owned`
(`ResetReuseEntry.held`). -/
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
  ResetReuseEntry.held.mpr
    ((ResetReuseEntryHeldCells.writeOwned (ResetReuseEntry.held.mp entry) fresh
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
  ResetReuseEntry.held.mpr
    (ResetReuseEntryHeldCells.naturalLet literalRefinement valueShape range fresh tokenFresh
      flagFresh (ResetReuseEntry.held.mp entry) evaluation)

/-- `ResetLets context token flag lets masked indices owned masked' indices' owned'`: the
constructor and literal `let`s `lets` at the entry of the body of a `resetjp` join point with the
parameters `token` and `flag`, from the masked locals `masked` (with the field indices `indices`)
and the owned locals `owned` to `masked'`, `indices'` and `owned'`. Each constructor `let` meets the
premises of `ResetReuseEntry.constructorLet`, each literal `let` (`natural`) binds a `Nat` literal
below `UInt32.size` at an object type to a fresh local (the premises of
`ResetReuseEntry.naturalLet`), each scalar literal `let` (`scalar`) binds an unboxed scalar literal
(`uint8` to `usize`) to a fresh local of no object type, and the next ones start from its lists,
with its local owned. -/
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

/-- `ResetLiterals primitives runtimeHeader lets`: when one of the `let`s `lets` binds a literal,
the literal step of `primitives` is the concrete relation and `runtimeHeader` has the
literal boundary of the emitted natural literals. It holds at every list without a literal `let`
(`ResetLiterals.of_ctor`). -/
def ResetLiterals (primitives : Runtime.Primitives) (runtimeHeader : Program.HeaderBoundary)
    (lets : List (LetDecl .impure)) : Prop :=
  ∀ declaration ∈ lets, ∀ literal, declaration.value = .lit literal →
    CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
      Nonempty (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
        runtimeHeader)

/-- `ResetLiterals` holds at every list of `let`s of constructors, for every primitives and
header. -/
theorem ResetLiterals.of_ctor {primitives : Runtime.Primitives}
    {runtimeHeader : Program.HeaderBoundary} {lets : List (LetDecl .impure)}
    (ctors : ∀ declaration ∈ lets, ∃ info arguments, declaration.value = .ctor info arguments) :
    ResetLiterals primitives runtimeHeader lets := by
  intro declaration member literal shape
  obtain ⟨info, arguments, ctor⟩ := ctors declaration member
  rw [ctor] at shape
  cases shape

/--
**The constructor `let`s at the entry of a reset block's body at open cells.** The constructor
`let`s `lets` of `ResetLets directContext token flag lets masked indices owned masked' indices'
owned'` extend a counted simulation of their continuation `inner` at `ResetReuseEntryHeldCells` of
`masked' ++ owned'`, `masked'`, `indices'` and the open reuse cells `cells` of enclosing reset
blocks to one of `lets` followed by `inner` at `ResetReuseEntryHeldCells` of `masked ++ owned`,
`masked`, `indices` and `cells`, at the same headroom, result relation, execution continuation,
lexical root `root` and Clight tail `clightTail`, for every frame, size of the reuse cell, list of
cells, each named by a frame value (`named`), and runtime that includes the constructor layer, when
the count `1` of each new object has room for increments by `headroom` (`room`) and the literal
premises hold if a `let` binds a literal (`literals`). Each constructor `let` is the counted
constructor step (`countedReferenceConstructorLetRecursiveWith` at the further entry premise
`True`) with the transport `ResetReuseEntryHeldCells.constructorLet`; each literal `let` is the
counted literal step (`countedNaturalLetRecursive`) with the transport
`ResetReuseEntryHeldCells.naturalLet`; each scalar literal `let` is the counted scalar literal step
(`countedScalarLiteralLetRecursive`) with the transport `ResetReuseEntryHeldCells.writeOwned`.
-/
theorem LocatedEntryRelation.countedResetLetsCellsRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {cells : List CertiLean.Runtime.Address}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {inner : Code .impure} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' : List FVarId} {indices indices' : List Nat}
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntryHeldCells directContext frame (masked' ++ owned') masked' indices' size
          token flag cells) inner root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices size token
        flag cells)
      (lets.foldr (fun declaration code => .let declaration code) inner) root clightTail := by
  induction chain with
  | nil => exact innerRecursive
  | cons valueShape arguments_eq reference objectTypes reorder keptMasked lengths fresh tokenFresh
      flagFresh _ restRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds
      exact
        countedReferenceConstructorLetRecursiveWith includes checkedProgramInput directContext_eq
          functionNames setterHeader valueShape reference room
          (fun holds typed evaluation =>
            ResetReuseEntryHeldCells.constructorLet valueShape arguments_eq reference objectTypes
              reorder keptMasked lengths fresh tokenFresh flagFresh named holds typed evaluation)
          (extra := fun _ _ _ => True) (fun _ _ _ _ _ => trivial)
          (by
            intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
              allocation targetMemory sourceState located
            exact withEntryPremises_append [_]
              (restRecursive (fun declaration member => literals declaration
                (List.mem_cons_of_mem _ member)) innerRecursive reservedValid rootAvoids rootBelow
                localsUnreserved located))
          reservedValid rootAvoids rootBelow localsUnreserved located counts holds trivial
  | natural valueShape range objectType fresh tokenFresh flagFresh _ restRecursive =>
      obtain ⟨literalRefinement, ⟨literalHeader⟩⟩ :=
        literals _ (List.mem_cons_self ..) _ valueShape
      exact
        LocatedEntryRelation.countedNaturalLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation =>
            ResetReuseEntryHeldCells.naturalLet literalRefinement valueShape range fresh
              tokenFresh flagFresh holds evaluation)
          (restRecursive (fun declaration member => literals declaration
            (List.mem_cons_of_mem _ member)) innerRecursive)
  | scalar valueShape scalarLiteral localScalar fresh tokenFresh flagFresh _ restRecursive =>
      obtain ⟨literalRefinement, -⟩ := literals _ (List.mem_cons_self ..) _ valueShape
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
            exact (holds.writeOwned fresh
              (fun other member => fresh other (List.mem_append_left _ member)) tokenFresh
              flagFresh unheaped fun _ lookup => localScalar _ lookup).perm List.perm_middle.symm)
          (restRecursive (fun declaration member => literals declaration
            (List.mem_cons_of_mem _ member)) innerRecursive)

/--
**The constructor `let`s at the entry of a reset block's body.** The constructor `let`s `lets` of
`ResetLets directContext token flag lets masked indices owned masked' indices' owned'` extend a
counted simulation of their continuation `inner` at `ResetReuseEntry` of `owned'`, `masked'` and
`indices'` to one of `lets` followed by `inner` at `ResetReuseEntry` of `owned`, `masked` and
`indices`, at the same headroom, result relation, execution continuation, lexical root `root` and
Clight tail `clightTail`, for every frame, size of the reuse cell and runtime that includes the
constructor layer, when the count `1` of each new object has room for increments by `headroom`
(`room`) and the literal premises hold if a `let` binds a literal (`literals`): the case of no
open cell of `LocatedEntryRelation.countedResetLetsCellsRecursive` at the owned locals
`masked ++ owned` (`ResetReuseEntry.held`).
-/
theorem LocatedEntryRelation.countedResetLetsRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (checkedProgramInput : program.input = certified.program)
    (directContext_eq :
      directContext = {
        resolved.context runtimeBoundary with
        currentFunction := functionDeclaration.name
        currentParameters := functionDeclaration.params
      })
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (setterHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {headroom : Nat} (room : 1 + headroom < 2 ^ 31)
    {frame : List CertiLean.Runtime.Value} {size : Nat} {token flag : FVarId}
    {inner : Code .impure} {lets : List (LetDecl .impure)}
    {masked owned masked' owned' : List FVarId} {indices indices' : List Nat}
    (chain : ResetLets directContext token flag lets masked indices owned masked' indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (innerRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (ResetReuseEntry directContext frame owned' masked' indices' size token flag) inner root
        clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntry directContext frame owned masked indices size token flag)
      (lets.foldr (fun declaration code => .let declaration code) inner) root clightTail := by
  rw [show ResetReuseEntry directContext frame owned' masked' indices' size token flag =
      ResetReuseEntryHeldCells directContext frame (masked' ++ owned') masked' indices' size token
        flag [] from funext fun _ => propext ResetReuseEntry.held] at innerRecursive
  rw [show ResetReuseEntry directContext frame owned masked indices size token flag =
      ResetReuseEntryHeldCells directContext frame (masked ++ owned) masked indices size token
        flag [] from funext fun _ => propext ResetReuseEntry.held]
  exact LocatedEntryRelation.countedResetLetsCellsRecursive includes checkedProgramInput
    directContext_eq functionNames setterHeader room chain literals
    (fun _ member => absurd member List.not_mem_nil) innerRecursive

/-- A constructor `let` with a runtime field changes no read of a local and no object at an open
reuse cell of `ResetCellsFact`, and its value is the next address, for every frame, list of owned
locals, list of cells, pending values, declaration and evaluation: it allocates at the next
address, which is no cell (`State.CellsOwnedBy.next_not_mem`). -/
theorem ResetCellsFact.constructorAway {primitives : Runtime.Primitives}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cells : List CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {declaration : LetDecl .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
    {state evaluatedState : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellsFact frame owned cells pending state)
    (valueShape : declaration.value = .ctor info arguments)
    (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
    (evaluation :
      EvalLet (Runtime.model primitives) state declaration.type declaration.value evaluatedState
        value) :
    (∀ id, evaluatedState.read id = state.read id) ∧
      (∀ cell ∈ cells, evaluatedState.heap cell = state.heap cell) ∧
        value = .heap state.next := by
  rw [valueShape] at evaluation
  obtain ⟨values, -, allocation⟩ := (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
  have allocated :=
    CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
  obtain rfl : (state.allocateConstructor info values).1 = evaluatedState :=
    congrArg Prod.fst allocated
  have nextOut : state.next ∉ cells := holds.owners.next_not_mem holds.below
  exact ⟨fun id => state.read_allocateConstructor info values id, fun cell member =>
    CertiLean.Runtime.State.allocate_preserves_lookup state _ cell fun same =>
      nextOut (same ▸ member), (congrArg Prod.snd allocated).symm⟩

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reuse block at open enclosing reuse cells, keeping a fact of the enclosing blocks.** Under
lexical entries anchored at `root` and before the Clight tail `clightTail`, the reuse block
`jp reusejp z := body; cases f ...` whose `cases f` is a switch that `reuseSwitchOf? reuseFuel
token` reads (`rsw`, whose arms jump to `reusejp`, `reuseTarget`) has a counted simulation from
`headroom` at `ResetReuseEntryHeldCells directContext frame held masked indices size token flag
cells` and a fact `keep`, for every frame, list of owned locals `held`, list of field locals
`masked`, list of indices, size, list `cells` of the open reuse cells of enclosing reset blocks,
fact `keep`, list of locals `guarded` and fact `bodyKeep`, when: a frame value names each cell of
`cells` (`named`); the premises of the reuse switch hold (`flagType`, `reference`, `room`, `fits`);
the slow reuse arm allocates from the locals `consumed` of `held`, of object type (`consumedArgs`,
`consumedTypes`), and keeps the others, `restOwned` (`slowReorder`, `allocFresh`); the fast reuse
arm stores the locals `reuseStoredLocals rsw.stores` and keeps the fields at the indices of `pairs`,
which pair locals of `masked` with their indices in `indices` (`keptPairs`), the indices of the
stores and of `pairs` are the positions of the `size` object fields (`storedPositions`), and the
same `restOwned` remain (`fastReorder`); `reusejp` has the one parameter `z`, whose name no local of
`restOwned` has (`reuseParams`, `zFresh`); no local of `guarded` has the name of the new local of
the slow reuse arm (`guardedFresh`); a write of a local whose name no local of `guarded` has keeps
`keep` (`keepWrite`), so does a step that keeps the reads of all locals and the objects at the open
cells (`keepHeap`), and so do the scalar and machine-word stores (`keepScalar`, `keepUSize`); the
write of a heap value to `z` gives `bodyKeep` from `keep` (`keepBind`); and the body of `reusejp`
has a simulation at `ResetCellsFact frame (z :: restOwned) cells []` and `bodyKeep` from
`headroom` under the join environment that contains `reuseJoin`, for every continuation with the
call continuation of `executionContinuation` and every emitted lowering of the body
(`reuseBodyRecursive`).

It is `countedReuseJoinTailRecursive`: the fast reuse arm at `ReuseCellsFact` at `cells`, entered by
`reuseArmFact_select`, whose stored values name no open cell, since the frame names each one and
every open cell has the count 1 (`ResetCellsFact.away_frame`), and ended by
`ReuseCellsFact.toCellsFact`, as the reuse cell is not an open cell and the frame owns the open
cells (`State.CellsOwnedBy.of_exclusive`), and by `ResetCellsFact.bindMove`; the slow reuse arm at
`ResetCellsFact` at `cells` (`ResetCellsFact.constructorLet`, `ResetCellsFact.scalarSet`,
`ResetCellsFact.usizeSet`, then `ResetCellsFact.bindMove`). The steps keep `keep`: the tag and
object stores of the fast reuse arm change only the reuse cell, which is no open cell; the
constructor `let` of the slow reuse arm allocates at an address that is no open cell
(`ResetCellsFact.constructorAway`) and writes its new local, which reads the new object; and each
jump writes to `z` the token, which reads the reuse cell, or the new local.
-/
theorem LocatedEntryRelation.countedHeldReuseJoinKeptRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat} {cells : List CertiLean.Runtime.Address}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (named : ∀ other ∈ cells, CertiLean.Runtime.Value.heap other ∈ frame)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ rsw.alloc.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    {bodyKeep : CertiLean.Runtime.State → Prop}
    (keepBind : ∀ {state : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address},
      keep state → bodyKeep (state.write z.fvarId (.heap address)))
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ =>
                    ResetCellsFact frame (z.fvarId :: restOwned) cells [] sourceState ∧
                      bodyKeep sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun source => ResetReuseEntryHeldCells directContext frame held masked indices size token
        flag cells source ∧ keep source)
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) root clightTail := by
  obtain ⟨_, _, _, _, allocArgs, -, -, -, -, allocValue, argsEq, -⟩ :=
    Source.Ownership.reuseSwitchOf?_eq_some reuseSwitch
  -- The reuse cell of a fast arm is no open cell: the frame owns the open cells.
  have cellAway : ∀ {cell : CertiLean.Runtime.Address} {code : Code .impure}
      {state : CertiLean.Runtime.State},
      ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token cell cells
        code state → cell ∉ cells := by
    intro cell code state fast member
    obtain ⟨_, _, _, _, _, _, _, tokenRead, -, -, cellFact, -⟩ := id fast
    exact cellFact.away_frame List.mem_cons_self (named cell member) (.heap cell)
      (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨token, List.mem_cons_self, tokenRead⟩)) rfl
  have keepAt : ∀ {state : CertiLean.Runtime.State} {address : CertiLean.Runtime.Address}
      {object : CertiLean.Runtime.HeapObject}, keep state → address ∉ cells →
        keep (state.replaceObject address object) := fun kept away =>
    keepHeap kept (fun _ => rfl) fun _ member =>
      CertiLean.Runtime.Heap.insert_other _ _ _ _ fun same => away (same ▸ member)
  have bindKeep : ∀ {args : Array (Arg .impure)} {y : FVarId}
      {state boundState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value}
      {address : CertiLean.Runtime.Address},
      args.toList = [.fvar y] → EvalArgs (Runtime.model primitives) state args.toList values →
        CertiLean.bindParams (Runtime.model primitives) [z] values state = some boundState →
          keep state → state.read y = some (.heap address) → bodyKeep boundState := by
    intro args y state boundState values address shape evaluated bound kept heap
    rw [shape] at evaluated
    obtain ⟨value, rfl, read⟩ := evalArgs_single evaluated
    obtain rfl : state.write z.fvarId value = boundState := Option.some.inj bound
    obtain rfl : value = .heap address := Option.some.inj (read.symm.trans heap)
    exact keepBind kept
  exact LocatedEntryRelation.countedReuseJoinTailRecursive
    (fact := fun source =>
      ResetReuseEntryHeldCells directContext frame held masked indices size token flag cells
        source ∧ keep source)
    (bodyFact := fun source => ResetCellsFact frame (z.fvarId :: restOwned) cells [] source ∧
      bodyKeep source)
    (armFact := fun code state => (∃ cell, reuseArmFact
      (ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token cell cells)
      (fun _ state =>
        ResetCellsFact frame held cells [] state ∧ ObjectLocalsBoxed directContext held state)
      code state) ∧ keep state)
    (allocatedFact := fun source =>
      ResetCellsFact frame (rsw.alloc.fvarId :: restOwned) cells [] source ∧ keep source ∧
        ∃ address, source.read rsw.alloc.fvarId = some (.heap address))
    constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader
    setters littleEndian compatibility header structural reuseSwitch reuseTarget flagType
    reference room
    (fun {source byte code} holds read chosen => ⟨by
      rcases holds.1 with ⟨cell, fields, flagRead, cellFact, tokenRead,
          ⟨object, usizeFields, scalarBytes, lookup, payload⟩, maskedReads, nonScalar,
          length⟩ |
        ⟨flagRead, covered, boxed⟩
      · cases flagRead.symm.trans read
        have keptReads :
            (pairs.map Prod.fst).map source.read =
              (pairs.map Prod.snd).map (fun index => fields[index]?) := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun pair member =>
            map_eq_of_mem_zip maskedReads pair (keptPairs pair member)
        have present :
            ∀ value ∈ ([] : List CertiLean.Runtime.Value) ++
                (pairs.map Prod.fst).filterMap source.read,
              CertiLean.Source.Ownership.Invariant.PresentValue source value := by
          intro value member
          rw [List.nil_append] at member
          obtain ⟨id, idMember, readId⟩ := List.mem_filterMap.mp member
          obtain ⟨⟨first, second⟩, pairMember, rfl⟩ := List.mem_map.mp idMember
          have inZip := keptPairs _ pairMember
          have field : source.read first = fields[second]? :=
            map_eq_of_mem_zip maskedReads _ inZip
          have heldMember : first ∈ held :=
            fastReorder.subset (List.mem_append_right _ (List.mem_append_left _
              (List.mem_map.mpr ⟨_, pairMember, rfl⟩)))
          cases value with
          | tagged _ => trivial
          | heap address =>
              exact cellFact.live address (List.mem_append_left _
                (List.mem_filterMap.mpr ⟨first, List.mem_cons_of_mem _ heldMember, readId⟩))
          | scalar scalar =>
              rw [readId] at field
              exact (nonScalar _ (List.mem_of_getElem? field.symm) scalar rfl).elim
        exact ⟨cell, reuseArmFact_select reuseSwitch
          (fun _ rest parsed => ⟨reuseFuel, rsw.stores, rsw.target, [], fields, [], parsed,
            tokenRead, ⟨object, usizeFields, scalarBytes, lookup, payload⟩,
            FieldPositions.of_reads keptReads (by rw [length]; exact storedPositions),
            cellFact.perm ((fastReorder.symm.cons token).filterMap _), present⟩)
          (fun one => absurd one (by decide)) chosen⟩
      · cases flagRead.symm.trans read
        exact ⟨0, reuseArmFact_select reuseSwitch (fun zero => absurd zero (by decide))
          (fun _ rest => ⟨covered, boxed⟩) chosen⟩, holds.2⟩)
    (fun {tag code source later value} ⟨⟨cell, holds⟩, kept⟩ read set => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells code source := holds
      refine ⟨⟨cell, reuseArmFact_setTag holds read set⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, tokenRead, -⟩ := id fast
      rw [tokenRead] at read
      cases read
      cases set
      exact keepAt kept (cellAway fast))
    (fun {index valueId next source later object value} ⟨⟨cell, holds⟩, kept⟩ read valueRead
        store => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells (.oset token index (.fvar valueId) next) source := holds
      have away := cellAway fast
      obtain ⟨_, _, _, _, _, pending, parsed, tokenRead, -, -, cellFact, -⟩ := fast
      obtain ⟨rest, -, rfl⟩ := storedFields_oset parsed
      have cellFact : ResetCellsFact frame
          (token :: valueId :: (reuseStoredLocals rest ++ (pairs.map Prod.fst ++ restOwned)))
          (cell :: cells) pending source := cellFact
      refine ⟨⟨cell, reuseArmFact_objectSet holds read valueRead
        (fun other member => cellFact.away_frame (List.mem_cons_of_mem _ member)
          (named other member) value (List.mem_append_right _ (List.mem_filterMap.mpr
            ⟨valueId, List.mem_cons_of_mem _ List.mem_cons_self, valueRead⟩)))
        store⟩, ?_⟩
      rw [tokenRead] at read
      cases read
      cases store
      exact keepAt kept away)
    (fun {index next source later object} ⟨⟨cell, holds⟩, kept⟩ read store => by
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells (.oset token index .erased next) source := holds
      refine ⟨⟨cell, reuseArmFact_objectSetErased holds read store⟩, ?_⟩
      obtain ⟨_, _, _, _, _, _, _, tokenRead, -⟩ := id fast
      rw [tokenRead] at read
      cases read
      cases store
      exact keepAt kept (cellAway fast))
    (fun {code state evaluatedState value} ⟨⟨_, covered, boxed⟩, kept⟩ evaluation => by
      obtain ⟨reads, heaps, valueEq⟩ := covered.constructorAway allocValue reference evaluation
      refine ⟨ResetCellsFact.constructorLet allocValue (argsEq.symm.trans consumedArgs) reference
        consumedTypes slowReorder allocFresh covered
        (fun other member => List.mem_append_right _ (named other member)) boxed evaluation,
        keepWrite (keepHeap kept reads heaps) fun other member => guardedFresh other member,
        state.next, ?_⟩
      rw [valueEq]
      exact (CertiLean.Runtime.State.read_write _ _ _ _).trans (ite_eq_left rfl))
    (fun holds step => ⟨holds.1.scalarSet step, keepScalar holds.2.1 step,
      by cases step <;> exact holds.2.2⟩)
    (fun holds step => ⟨holds.1.usizeSet step, keepUSize holds.2.1 step,
      by cases step <;> exact holds.2.2⟩) fits
    (fun {args} shape {state boundState values} holds evaluated bound => by
      obtain ⟨⟨cell, holds⟩, kept⟩ := holds
      rw [reuseParams] at bound
      have fast : ReuseCellsFact frame restOwned (pairs.map Prod.fst) (pairs.map Prod.snd) token
          cell cells (.jmp rsw.target _) state := holds
      obtain ⟨_, _, _, _, _, _, _, tokenRead, -, -, cellFact, -⟩ := id fast
      have fresh : cell ∉ cells := fun member =>
        cellFact.away_frame List.mem_cons_self (named cell member) (.heap cell)
          (List.mem_append_right _
            (List.mem_filterMap.mpr ⟨token, List.mem_cons_self, tokenRead⟩)) rfl
      have owners :
          state.CellsOwnedBy cells ((token :: restOwned).filterMap state.read ++ frame) :=
        CertiLean.Runtime.State.CellsOwnedBy.of_exclusive fun other member => by
          obtain ⟨object, lookup, references⟩ :=
            cellFact.exclusive other (List.mem_cons_of_mem _ member)
          exact ⟨object, lookup, references, List.mem_append_right _ (named other member)⟩
      exact ⟨ResetCellsFact.bindMove (fast.toCellsFact fresh owners) shape zFresh evaluated bound,
        bindKeep shape evaluated bound kept tokenRead⟩)
    (fun {args} shape {state boundState values} holds evaluated bound => by
      rw [reuseParams] at bound
      obtain ⟨_, allocRead⟩ := holds.2.2
      exact ⟨ResetCellsFact.bindMove holds.1 shape zFresh evaluated bound,
        bindKeep shape evaluated bound holds.2.1 allocRead⟩)
    (fun same => reuseBodyRecursive same)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The reuse block at the entry fact with held locals.** Under lexical entries anchored at `root` and
before the Clight tail `clightTail`, the reuse block `jp reusejp z := body; cases f ...` whose
`cases f` is a switch that `reuseSwitchOf? reuseFuel token` reads (`rsw`, whose arms jump to
`reusejp`, `reuseTarget`) has a counted simulation from `headroom` at `ResetReuseEntryHeld
directContext frame held masked indices size token flag`, for every frame, list of owned locals
`held`, list of field locals `masked`, list of indices and size, when: the premises of the reuse
switch hold (`flagType`, `reference`, `room`, `fits`); the slow reuse arm allocates from the locals
`consumed` of `held`, of object type (`consumedArgs`, `consumedTypes`), and keeps the others,
`restOwned` (`slowReorder`, `allocFresh`); the fast reuse arm stores the locals `reuseStoredLocals
rsw.stores` and keeps the fields at the indices of `pairs`, which pair locals of `masked` with their
indices in `indices` (`keptPairs`), the indices of the stores and of `pairs` are the positions of
the `size` object fields (`storedPositions`), and the same `restOwned` remain (`fastReorder`);
`reusejp` has the one parameter `z`, whose name no local of `restOwned` has (`reuseParams`,
`zFresh`); and the body of `reusejp` has a simulation at `CoveredFact frame (z :: restOwned)` from
`headroom` under the join environment that contains `reuseJoin`, for every continuation with the
call continuation of `executionContinuation` and every emitted lowering of the body
(`reuseBodyRecursive`). It is `LocatedEntryRelation.countedHeldReuseJoinKeptRecursive` at no open
cell of an enclosing reset block and the facts `True`, where `ResetCellsFact` with no pending value is the covered fact
(`ResetCellsFact.nil_iff`).
-/
theorem LocatedEntryRelation.countedHeldReuseJoinRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {headroom : Nat}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (structural :
      JumpStructuralEnvironment program runtime projectionIds directContext lowered
        functionContinuation root)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives projectionIds directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (ResetReuseEntryHeld directContext frame held masked indices size token flag)
      (.jp reuseJoin (.cases (.mk typeName resultType flag ⟨alternatives⟩))) root clightTail := by
  have kept := LocatedEntryRelation.countedHeldReuseJoinKeptRecursive (cells := [])
    (keep := fun _ => True) (guarded := []) (bodyKeep := fun _ => True) (typeName := typeName)
    (resultType := resultType) (clightTail := clightTail)
    constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
    littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
    reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
    storedPositions fastReorder zFresh (fun _ member => absurd member List.not_mem_nil)
    (fun _ member => absurd member List.not_mem_nil)
    (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ => trivial) (fun same => by
      intro _ _ _ _ bodyLowering
      simp only [ResetCellsFact.nil_iff, and_true]
      exact reuseBodyRecursive same bodyLowering)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact kept valid avoids below unreserved located counts ⟨holds, trivial⟩

end CertiLean.CompCert.V318.Concrete.Runtime
