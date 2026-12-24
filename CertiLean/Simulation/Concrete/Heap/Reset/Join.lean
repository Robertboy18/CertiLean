/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Reset.Block

/-!
# The covered run of a `resetjp` block

Lean's reset expansion of an owned discriminant `x` declares the join point
`jp resetjp t f := del t; rest` and continues with the switch `let c := isShared x; cases c` that
`Source.Ownership.resetSwitchOf?` reads: the fast arm
`(let u := oproj[i] x; dec u)*; jmp resetjp x c` releases the fields of `x` at the indices of
`released`, the slow arm
`(inc z)*; dec x; jmp resetjp ◾ c` increments the locals `masked` that hold the other fields.

* `Source.Ownership.resetArmsTyped next`: every alternative of the switch `next` has projected
  locals of object type (`releasedTyped`); `IsAlternative.typed` gives it for each alternative.
* `ResetSplit x released masked`: `x` reads a cell that holds a constructor whose object fields
  are, up to order, the fields at the indices of `released` and the values of the locals `masked`.
  `ResetSplit.write`: writing a local whose name is not that of `x` or of a local of `masked`
  keeps it.
* `ResetPositions x released masked indices`: each local of `masked` reads the field at its index
  in `indices`, and the indices of `released` and `indices` are, up to order, the positions of the
  object fields. `ResetSplit.of_positions`: it gives `ResetSplit x released masked`.
* `ResetCellFact.toCoveredFact`: at the end of the fast arm, when the children of the reuse cell are
  the pending values and the values of the moved locals, the fast-arm fact gives the covered fact
  of the other owned locals (`State.CoversExcept.releaseCell`).
  The steps of the fast arm of a reuse switch keep the fast-arm fact:
  `ResetCellFact.replaceCell` (any object of the same count with a constructor payload at the
  reuse cell), `ResetCellFact.storeField` (a store `oset t[i] := y`), `ResetCellFact.setTag` (a
  `setTag t tag`), `ResetCellFact.pend` and `ResetCellFact.pendTagged` (the value of an owned local,
  or a tagged value, becomes pending), and `ResetCellFact.objectSet` (a store `oset t[i] := v` of
  the owned local `v`, which moves its value to the pending values). All but `objectSet` are the
  cases of one cell of the lemmas of `ResetCellsFact` of the same names (`releaseCell` for
  `toCoveredFact`), which hold at a list of open reuse cells.
* `FieldPositions fields remaining done kept pending keptValues`: the indices of the stores to come,
  of the stores made and of the kept fields are, up to order, the positions of the object fields
  of the reuse cell, and the fields at the stores made and at the kept indices are the pending and
  the kept values. `FieldPositions.set`: a store at the next index keeps it.
  `FieldPositions.perm`: with no store left, the fields are, up to order, the pending values
  followed by the kept values (the split that `ResetCellFact.toCoveredFact` takes).
  `FieldPositions.of_reads`: before the first store, from the reads of the kept locals.
* `ReuseCellsFact frame owned kept keptIndices t cell cells code`: the state along the fast arm of
  a reuse switch on the token `t` whose rest `code` is the stores `(oset t[i] := y)*; jmp r t`,
  while the reuse cells `cells` of enclosing reset blocks are open: the field positions of the
  reuse cell, the fast-arm fact at the cells `cell :: cells` with the locals still to be stored
  owned, and the presence of the pending and kept values. `ReuseCellFact` is its abbreviation at
  no open cell. `ReuseCellsFact.objectSetWith` (a store whose value becomes pending), its
  instances `ReuseCellsFact.objectSet` (a local) and `ReuseCellsFact.objectSetErased` (the erased
  value), and `ReuseCellsFact.setTag` keep it, and the `ReuseCellFact` lemmas of the same names are
  their cases at no open cell; at the jump, `ReuseCellsFact.toCellsFact` gives the fast-arm fact
  at `cells` of `t` and the other owned locals, and `ReuseCellFact.toCoveredFact` its case at no
  open cell, the covered fact.
* `reuseArmFact fast slow`: the arm fact of a reuse switch read off the code (`slow` at the
  allocation `let`, `fast` after a `setTag` and at the other codes). `ReuseCellsFact.reuseArmFact`
  enters it, and `reuseArmFact_setTag`, `reuseArmFact_objectSet` and
  `reuseArmFact_objectSetErased` are the `tagged`, `stored` and `storedErased` premises of
  `countedReuseSwitchTailRecursive` at `fast := ReuseCellsFact …`, for every list of open cells.
  `reuseArmFact_select`: the arm that a tag selects from the alternatives of a reuse switch has the
  arm fact.
* `JumpStructuralEnvironment.countedCoveredResetJoinRecursive`: the whole block `.jp decl next`
  has a counted simulation at the covered fact `CoveredFact frame (x :: owned)` together with
  `ResetSplit x released masked`, from the headroom `headroom + masked.length`, when `rest` has one
  at `CoveredFact frame (masked ++ owned)` from `headroom`. The steps: the `jp` step
  (`CountedLocatedRecursiveWith.joinPoint`); the switch (`countedResetSwitchRecursive`), whose
  observation writes only `c`; the fast arm (`countedResetFastArmRecursive`, entered by
  `ResetArmFact.of_exclusiveLive` with the locals `masked` kept, at the headroom raised by
  `CountsReady.mono`); and the slow arm (`countedResetSlowArmRecursive`, which uses one unit of
  headroom per increment).

It holds for every program, every join declaration whose continuation `resetSwitchOf?` reads,
every frame and list of owned locals, and every `rest` that emits no join point; the facts along
the arms are the covered facts of the two arm theorems, so no fact is left to the caller but the
entry fact and the simulation of `rest`.
-/

namespace CertiLean.Source.Ownership

open Lean Lean.Compiler.LCNF

/-- `resetArmsTyped next`: `next` is a `cases` behind one `let`, and in every alternative each
projected local of a fast arm has an object type (`releasedTyped`). -/
def resetArmsTyped : Code .impure → Bool
  | .let _ (.cases cases) => cases.alts.toList.all fun alt => releasedTyped alt.getCode
  | _ => false

/-- Every alternative of a switch whose arms are typed (`resetArmsTyped`) has object-typed
projected locals. -/
theorem IsAlternative.typed {next code : Code .impure} (alternative : IsAlternative next code)
    (typed : resetArmsTyped next = true) : releasedTyped code = true := by
  obtain ⟨declaration, cases, rfl, alt, member, rfl⟩ := alternative
  simp only [resetArmsTyped, List.all_eq_true] at typed
  exact typed alt member

end CertiLean.Source.Ownership

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- `ResetSplit x released masked state`: `x` reads `.heap cell`, the object at `cell` is a
constructor, and its object fields are, up to order, the fields at the indices of `released` and
the values of the locals `masked`. -/
def ResetSplit (x : FVarId) (released : List (FVarId × Nat)) (masked : List FVarId)
    (state : CertiLean.Runtime.State) : Prop :=
  ∃ cell object fields usizeFields scalarBytes, state.read x = some (.heap cell) ∧
    state.heap cell = some object ∧ object.payload = .constructor fields usizeFields scalarBytes ∧
    fields.Perm (released.filterMap (fun pair => fields[pair.2]?) ++ masked.filterMap state.read)

/-- Writing a local whose name is neither that of `x` nor that of a local of `masked` keeps
`ResetSplit x released masked`, for every split and value: the heap stays, and so do the values of
`x` and of `masked`. -/
theorem ResetSplit.write {x localId : FVarId} {released : List (FVarId × Nat)}
    {masked : List FVarId} {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetSplit x released masked state) (originFresh : x.name ≠ localId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ localId.name) :
    ResetSplit x released masked (state.write localId value) := by
  obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, split⟩ := holds
  refine ⟨cell, object, fields, usizeFields, scalarBytes, ?_, lookup, payload, ?_⟩
  · rw [CertiLean.Runtime.State.read_write_of_name_ne _ _ _ _ originFresh]
    exact read
  · rw [CertiLean.Source.Ownership.Invariant.filterMap_read_write maskedFresh]
    exact split

/-- Reading a list at each of its positions gives the list back. -/
theorem filterMap_getElem?_range {α : Type} :
    ∀ list : List α, (List.range list.length).filterMap (fun index => list[index]?) = list
  | [] => rfl
  | head :: tail => by
      rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
      exact congrArg (head :: ·) (filterMap_getElem?_range tail)

/-- `ResetPositions x released masked indices state`: the field positions of a reset. `x` reads
`.heap cell`, the object at `cell` is a constructor with the object fields `fields`, the locals
`masked` read the fields at the indices `indices`, and the indices of `released` followed by
`indices` are, up to order, the positions of `fields`. -/
def ResetPositions (x : FVarId) (released : List (FVarId × Nat)) (masked : List FVarId)
    (indices : List Nat) (state : CertiLean.Runtime.State) : Prop :=
  ∃ cell object fields usizeFields scalarBytes, state.read x = some (.heap cell) ∧
    state.heap cell = some object ∧ object.payload = .constructor fields usizeFields scalarBytes ∧
    masked.map state.read = indices.map (fun index => fields[index]?) ∧
    (released.map Prod.snd ++ indices).Perm (List.range fields.length)

/-- `ResetSplit x released masked` from the field positions `ResetPositions x released masked
indices`, for every split, list of indices and state: the fields at the indices of `released` and
at `indices` are, up to order, all the fields. -/
theorem ResetSplit.of_positions {x : FVarId} {released : List (FVarId × Nat)}
    {masked : List FVarId} {indices : List Nat} {state : CertiLean.Runtime.State}
    (holds : ResetPositions x released masked indices state) :
    ResetSplit x released masked state := by
  obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, maskedReads,
    positions⟩ := holds
  refine ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, ?_⟩
  have releasedFields :
      released.filterMap (fun pair => fields[pair.2]?) =
        (released.map Prod.snd).filterMap (fun index => fields[index]?) := by
    simp only [List.filterMap_map, Function.comp_def]
  have maskedFields :
      masked.filterMap state.read = indices.filterMap (fun index => fields[index]?) := by
    have mapped := congrArg (List.filterMap id) maskedReads
    simp only [List.filterMap_map, Function.comp_def, id_eq] at mapped
    exact mapped
  rw [releasedFields, maskedFields, ← List.filterMap_append]
  have spread := List.Perm.filterMap (fun index => fields[index]?) positions
  rw [filterMap_getElem?_range] at spread
  exact spread.symm

/-- **The end of the fast arm.** When the synchronous children `children` of the object at the
reuse cell `cell` are, up to order, the pending values and the values of the locals `moved`, and
each child is a tagged value or a present object, the fast-arm fact with `moved` owned in front of
`owned` gives the covered fact `CoveredFact frame owned`, for every frame, lists of owned locals,
cell, pending values and state: `State.CoversExcept.releaseCell` counts the edges of `cell` again
in place of the roots `children`. The converse of `ResetCellFact.ofCoveredFact`. -/
theorem ResetCellFact.toCoveredFact {frame : List CertiLean.Runtime.Value}
    {owned moved : List FVarId} {cell : CertiLean.Runtime.Address}
    {object : CertiLean.Runtime.HeapObject} {children pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State}
    (holds : ResetCellFact frame (moved ++ owned) cell pending state)
    (lookup : state.heap cell = some object)
    (cellChildren : object.payload.synchronousChildren? = some children)
    (split : children.Perm (pending ++ moved.filterMap state.read))
    (present : ∀ value ∈ children,
      CertiLean.Source.Ownership.Invariant.PresentValue state value) :
    CoveredFact frame owned state :=
  ResetCellsFact.nil_iff.mp
    (ResetCellsFact.releaseCell (holds := holds) lookup cellChildren split present
      List.not_mem_nil fun _ member => absurd member List.not_mem_nil)

/-- **A replacement of the reuse cell.** Replacing the object at the reuse cell `cell` by an object
with the same count and a constructor payload keeps the fast-arm fact, for every frame, list of
owned locals, cell, pending values, state and replacement: the cover does not count the edges of
`cell` (`State.CoversExcept.replaceCell`), the locals read the same values, the other objects stay,
and the cell stays a single-threaded constructor (`State.CascadeHeap.replaceObject`). -/
theorem ResetCellFact.replaceCell {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {stored replacement : CertiLean.Runtime.HeapObject}
    {fields : List CertiLean.Runtime.Value} {usizeFields : List UInt64}
    {scalarBytes : List UInt8}
    (holds : ResetCellFact frame owned cell pending state)
    (storedLookup : state.heap cell = some stored)
    (header : replacement.header.references = stored.header.references)
    (payload : replacement.payload = .constructor fields usizeFields scalarBytes) :
    ResetCellFact frame owned cell pending (state.replaceObject cell replacement) :=
  ResetCellsFact.replaceCell (holds := holds) (List.mem_singleton_self cell) storedLookup
    header payload

/-- **A field value handed to the reuse cell.** On the fast arm at the reuse cell `cell` that the
first owned local `t` names, the value of the next owned local `v` moves from the owned locals to
the pending values, for every frame, list of owned locals, cell, pending values and state: the
roots of the cover are the same up to order, and `t` still owns the cell of count 1. -/
theorem ResetCellFact.pend {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {t v : FVarId} {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {state : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame (t :: v :: owned) cell pending state)
    (token : state.read t = some (.heap cell)) (read : state.read v = some value) :
    ResetCellFact frame (t :: owned) cell (value :: pending) state :=
  ResetCellsFact.pend (holds := holds) token read fun _ member =>
    absurd member List.not_mem_nil

/-- **A store into the reuse cell.** On the fast arm at the reuse cell `cell`, a store
`oset t[index] := y` into the object at `cell` keeps the fast-arm fact, for every frame, list of
owned locals, cell, pending values, index, value and state: the store replaces the object at `cell`
by one with the same header (`HeapObject.withObjectField_header`), whose edges the cover does not
count (`ResetCellFact.replaceCell`). -/
theorem ResetCellFact.storeField {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {index : Nat} {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame owned cell pending source)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later) :
    ResetCellFact frame owned cell pending later :=
  ResetCellsFact.storeField (holds := holds) (List.mem_singleton_self cell) store

/-- **A store of the next owned local into the reuse cell.** On the fast arm at the reuse cell
`cell` that the first owned local `t` names, the store `oset t[index] := v` of the next owned local
`v` moves the value of `v` from the owned locals to the pending values, for every frame, list of
owned locals, cell, pending values, index and state: `ResetCellsFact.objectSet` at `[cell]`. -/
theorem ResetCellFact.objectSet {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {t v : FVarId} {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value}
    {index : Nat} {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ResetCellFact frame (t :: v :: owned) cell pending source)
    (token : source.read t = some (.heap cell)) (read : source.read v = some value)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later) :
    ResetCellFact frame (t :: owned) cell (value :: pending) later :=
  ResetCellsFact.objectSet (holds := holds) token read
    (fun _ member => absurd member List.not_mem_nil) store

/-- **A pending tagged value.** A tagged value (the erased value `.tagged 0`, for instance) may be
added to the pending values of the fast-arm fact, for every frame, list of owned locals, cell,
pending values, tag and state: a tagged root counts no address. With `ResetCellFact.storeField` it
gives the store `oset t[index] := ◾` of the erased value into the reuse cell. -/
theorem ResetCellFact.pendTagged {frame : List CertiLean.Runtime.Value}
    {owned : List FVarId} {cell : CertiLean.Runtime.Address}
    {pending : List CertiLean.Runtime.Value} {state : CertiLean.Runtime.State}
    (holds : ResetCellFact frame owned cell pending state) (tag : Nat) :
    ResetCellFact frame owned cell (.tagged tag :: pending) state :=
  ResetCellsFact.pendTagged (holds := holds) tag

/-- **A tag set on the reuse cell.** On the fast arm at the reuse cell `cell`, the step
`setTag t tag` keeps the fast-arm fact, for every frame, list of owned locals, cell, pending values,
tag and state: the new header has the same count and the payload stays
(`ResetCellFact.replaceCell`). -/
theorem ResetCellFact.setTag {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    {cell : CertiLean.Runtime.Address} {pending : List CertiLean.Runtime.Value} {tag : Nat}
    {source later : CertiLean.Runtime.State}
    (holds : ResetCellFact frame owned cell pending source)
    (set : CertiLean.Runtime.SetTag (.heap cell) tag source later) :
    ResetCellFact frame owned cell pending later :=
  ResetCellsFact.setTag (holds := holds) (List.mem_singleton_self cell) set

/-- `FieldPositions fields remaining done kept pending keptValues`: the positions of the object
fields `fields` of the reuse cell along the fast arm of a reuse switch. The indices `remaining`
(the stores still to come, in order), `done` (the stores made, the last one first) and `kept` (the
fields no store changes) are, up to order, the positions of `fields` (`positions`); the fields at
`done` are the values `pending`, in order (`doneFields`), and the fields at `kept` are the values
`keptValues`, in order (`keptFields`). -/
structure FieldPositions {α : Type} (fields : List α) (remaining done kept : List Nat)
    (pending keptValues : List α) : Prop where
  positions : (remaining ++ done ++ kept).Perm (List.range fields.length)
  doneFields : done.map (fun index => fields[index]?) = pending.map some
  keptFields : kept.map (fun index => fields[index]?) = keptValues.map some

/-- **A store at the next position.** Setting the field at the next index `index` of the stores
still to come to `value` moves `index` to the stores made and `value` to the pending values, for
every list of fields, lists of indices and values and value: the indices have no repeats, so the
fields at the other indices stay. -/
theorem FieldPositions.set {α : Type} {fields : List α} {index : Nat}
    {remaining done kept : List Nat} {pending keptValues : List α} {value : α}
    (holds : FieldPositions fields (index :: remaining) done kept pending keptValues) :
    FieldPositions (fields.set index value) remaining (index :: done) kept (value :: pending)
      keptValues := by
  obtain ⟨positions, doneFields, keptFields⟩ := holds
  simp only [List.cons_append] at positions
  obtain ⟨fresh, -⟩ := List.nodup_cons.mp (positions.nodup_iff.mpr List.nodup_range)
  have bound : index < fields.length := List.mem_range.mp (positions.subset List.mem_cons_self)
  have unchanged : ∀ other ∈ remaining ++ done ++ kept,
      (fields.set index value)[other]? = fields[other]? := fun other member =>
    List.getElem?_set_ne fun (same : index = other) => fresh (same ▸ member)
  have doneSame : done.map (fun other => (fields.set index value)[other]?) =
      done.map (fun other => fields[other]?) :=
    List.map_congr_left fun other member =>
      unchanged other (List.mem_append_left kept (List.mem_append_right remaining member))
  have keptSame : kept.map (fun other => (fields.set index value)[other]?) =
      kept.map (fun other => fields[other]?) :=
    List.map_congr_left fun other member =>
      unchanged other (List.mem_append_right (remaining ++ done) member)
  have moved :
      (remaining ++ index :: done ++ kept).Perm (index :: (remaining ++ done ++ kept)) := by
    simpa only [List.cons_append] using
      (List.perm_middle (a := index) (l₁ := remaining) (l₂ := done)).append_right kept
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_set]
    exact moved.trans positions
  · simp only [List.map_cons, List.getElem?_set_self bound, doneSame, doneFields]
  · rw [keptSame, keptFields]

/-- **The positions with no store left.** When every store is made, the fields are, up to order,
the stored values followed by the kept values, for every list of fields and lists of indices and
values: the indices are the positions of the fields (`filterMap_getElem?_range`). -/
theorem FieldPositions.perm {α : Type} {fields : List α} {done kept : List Nat}
    {pending keptValues : List α} (holds : FieldPositions fields [] done kept pending keptValues) :
    fields.Perm (pending ++ keptValues) := by
  obtain ⟨positions, doneFields, keptFields⟩ := holds
  have read : ∀ (indices : List Nat) (values : List α),
      indices.map (fun index => fields[index]?) = values.map some →
        indices.filterMap (fun index => fields[index]?) = values := by
    intro indices values mapped
    have filtered := congrArg (List.filterMap id) mapped
    rw [List.filterMap_map, List.filterMap_map] at filtered
    exact filtered.trans List.filterMap_some
  have spread := positions.filterMap (fun index => fields[index]?)
  rw [List.nil_append, List.filterMap_append, read done pending doneFields,
    read kept keptValues keptFields, filterMap_getElem?_range] at spread
  exact spread.symm

/-- **The positions before the first store.** When the locals `kept` read the fields at the
indices `keptIndices`, and the indices `stored` of the stores followed by `keptIndices` are, up to
order, the positions of `fields`, `FieldPositions fields stored [] keptIndices []` holds with the
values of `kept` as the kept values, for every list of fields, lists of indices and of locals and
state: each kept index is a position, so each local of `kept` reads a value. -/
theorem FieldPositions.of_reads {fields : List CertiLean.Runtime.Value}
    {stored keptIndices : List Nat} {kept : List FVarId} {state : CertiLean.Runtime.State}
    (keptReads : kept.map state.read = keptIndices.map (fun index => fields[index]?))
    (positions : (stored ++ keptIndices).Perm (List.range fields.length)) :
    FieldPositions fields stored [] keptIndices [] (kept.filterMap state.read) := by
  refine ⟨by simpa only [List.append_nil] using positions, rfl, ?_⟩
  have present : ∀ value ∈ kept.map state.read, value.isSome := by
    rw [keptReads]
    intro value member
    obtain ⟨index, indexMember, rfl⟩ := List.mem_map.mp member
    have bound := List.mem_range.mp (positions.subset (List.mem_append_right _ indexMember))
    simp [bound]
  rw [List.map_filterMap_some_eq_filter_map_isSome, List.filter_eq_self.mpr present, keptReads]

/-- The locals that the stores `stores` of the fast arm of a reuse switch move into the reuse cell,
in order: the stores of a local, not those of the erased value. -/
def reuseStoredLocals (stores : List (Nat × Arg .impure)) : List FVarId :=
  stores.filterMap fun store => match store.2 with
    | .fvar valueId => some valueId
    | _ => none

/-- `ReuseCellsFact frame owned kept keptIndices t cell cells code state`: the state along the fast
arm of a reuse switch on the token `t` while the reuse cells `cells` of enclosing reset blocks are
open, whose rest `code` is the stores `(oset t[i] := y)*; jmp r t`
(`Source.Ownership.storedFields`). The token reads the reuse cell `cell`, which holds a constructor
with the object fields `fields`; the indices of the stores still to come, the indices of the
stores made and `keptIndices` are, up to order, the positions of `fields`, the stores made wrote
the values `pending`, and the fields at `keptIndices` are the values of the locals `kept`
(`FieldPositions`). The fast-arm fact at the cells `cell :: cells` holds with `t`, the locals still
to be stored, `kept` and `owned` owned (`ResetCellsFact`), and the pending values and the values of
`kept` are tagged values or present objects. -/
def ReuseCellsFact (frame : List CertiLean.Runtime.Value) (owned kept : List FVarId)
    (keptIndices : List Nat) (t : FVarId) (cell : CertiLean.Runtime.Address)
    (cells : List CertiLean.Runtime.Address) (code : Code .impure)
    (state : CertiLean.Runtime.State) : Prop :=
  ∃ fuel stores target done fields pending,
    Source.Ownership.storedFields t fuel code = some (stores, target) ∧
    state.read t = some (.heap cell) ∧
    (∃ object usizeFields scalarBytes, state.heap cell = some object ∧
      object.payload = .constructor fields usizeFields scalarBytes) ∧
    FieldPositions fields (stores.map Prod.fst) done keptIndices pending
      (kept.filterMap state.read) ∧
    ResetCellsFact frame (t :: (reuseStoredLocals stores ++ (kept ++ owned))) (cell :: cells)
      pending state ∧
    ∀ value ∈ pending ++ kept.filterMap state.read,
      CertiLean.Source.Ownership.Invariant.PresentValue state value

/-- `ReuseCellFact frame owned kept keptIndices t cell code state`: the state along the fast arm of
a reuse switch on the token `t`, whose rest `code` is the stores `(oset t[i] := y)*; jmp r t`
(`Source.Ownership.storedFields`), with no open reuse cell of an enclosing reset block, that is
`ReuseCellsFact` at no cell `[]`. The token reads the reuse cell `cell`, which holds a constructor
with the object fields `fields`; the indices of the stores still to come, the indices of the
stores made and `keptIndices` are, up to order, the positions of `fields`, the stores made wrote
the values `pending`, and the fields at `keptIndices` are the values of the locals `kept`
(`FieldPositions`). The fast-arm fact holds with `t`, the locals still to be stored, `kept` and
`owned` owned (`ResetCellFact`), and the pending values and the values of `kept` are tagged values
or present objects. -/
abbrev ReuseCellFact (frame : List CertiLean.Runtime.Value) (owned kept : List FVarId)
    (keptIndices : List Nat) (t : FVarId) (cell : CertiLean.Runtime.Address)
    (code : Code .impure) (state : CertiLean.Runtime.State) : Prop :=
  ReuseCellsFact frame owned kept keptIndices t cell [] code state

/-- The parse of the stores at an object store into the token: the store comes first, and the
rest parses with one unit of fuel less, for every token, fuel, index, argument, rest and parse. -/
theorem storedFields_oset {t target : FVarId} {fuel index : Nat} {argument : Arg .impure}
    {next : Code .impure} {stores : List (Nat × Arg .impure)}
    (parsed : Source.Ownership.storedFields t fuel (.oset t index argument next) =
      some (stores, target)) :
    ∃ rest, Source.Ownership.storedFields t (fuel - 1) next = some (rest, target) ∧
      stores = (index, argument) :: rest := by
  cases fuel with
  | zero => simp [Source.Ownership.storedFields] at parsed
  | succ fuel =>
    rcases Source.Ownership.storedFields_succ_eq_some parsed with
      ⟨_, _, _, rest, same, parsedNext, rfl⟩ | ⟨_, same, -, -⟩
    · cases same
      exact ⟨rest, parsedNext, rfl⟩
    · cases same

/-- **A store into the reuse cell at open enclosing cells.** On the fast arm of a reuse switch at
the reuse cell `cell` while the reuse cells `cells` of enclosing reset blocks are open, the next
store `oset t[index] := y` of the argument `y` keeps the fact on the rest of the stores, for every
frame, lists of owned and kept locals, kept indices, token, cell, list of cells, index, argument,
rest, state and value, when the store writes `value` and `step` makes it pending in the fast-arm
fact at `cell :: cells` and present: the index moves to the stores made (`FieldPositions.set`),
and replacing the cell keeps every present object present. -/
theorem ReuseCellsFact.objectSetWith {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address} {index : Nat}
    {argument : Arg .impure} {next : Code .impure} {source later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells
      (.oset t index argument next) source)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later)
    (step : ∀ rest pending, source.read t = some (.heap cell) →
      ResetCellsFact frame (t :: (reuseStoredLocals ((index, argument) :: rest) ++ (kept ++ owned)))
        (cell :: cells) pending source →
      ResetCellsFact frame (t :: (reuseStoredLocals rest ++ (kept ++ owned))) (cell :: cells)
        (value :: pending) later ∧
        CertiLean.Source.Ownership.Invariant.PresentValue source value) :
    ReuseCellsFact frame owned kept keptIndices t cell cells next later := by
  obtain ⟨fuel, stores, target, done, fields, pending, parsed, token,
    ⟨object, usizeFields, scalarBytes, lookup, payload⟩, positions, cellFact, present⟩ := holds
  obtain ⟨rest, parsedNext, rfl⟩ := storedFields_oset parsed
  obtain ⟨stepped, presentValue⟩ := step rest pending token cellFact
  have positions : FieldPositions fields (index :: rest.map Prod.fst) done keptIndices pending
      (kept.filterMap source.read) := positions
  obtain rfl : later = source.replaceObject cell (object.withObjectField index value) := by
    cases store with
    | constructor foundLookup _ _ _ =>
      rw [lookup] at foundLookup
      cases foundLookup
      rfl
  have reads : (source.replaceObject cell (object.withObjectField index value)).read =
      source.read :=
    funext fun fvarId => CertiLean.Runtime.State.replaceObject_read _ _ _ fvarId
  refine ⟨fuel - 1, rest, target, index :: done, fields.set index value, value :: pending,
    parsedNext, token,
    ⟨object.withObjectField index value, usizeFields, scalarBytes,
      CertiLean.Runtime.Heap.insert_self _ _ _,
      by simp only [CertiLean.Runtime.HeapObject.withObjectField, payload]⟩,
    ?_, stepped, ?_⟩
  · rw [reads]
    exact positions.set
  · rw [reads]
    intro member inList
    apply CertiLean.Source.Ownership.Invariant.PresentValue.mono
      (fun _ found => source.replaceObject_isSome cell _ found)
    rw [List.cons_append] at inList
    rcases List.mem_cons.mp inList with rfl | other
    · exact presentValue
    · exact present member other

/-- **A store into the reuse cell.** On the fast arm of a reuse switch at the reuse cell `cell`, the
next store `oset t[index] := y` of the argument `y` keeps the fact on the rest of the stores, for
every frame, lists of owned and kept locals, kept indices, token, cell, index, argument, rest,
state and value, when the store writes `value` and `step` makes it pending in the fast-arm fact
and present: the index moves to the stores made (`FieldPositions.set`), and replacing the cell
keeps every present object present. -/
theorem ReuseCellFact.objectSetWith {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {index : Nat} {argument : Arg .impure}
    {next : Code .impure} {source later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ReuseCellFact frame owned kept keptIndices t cell (.oset t index argument next) source)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later)
    (step : ∀ rest pending, source.read t = some (.heap cell) →
      ResetCellFact frame (t :: (reuseStoredLocals ((index, argument) :: rest) ++ (kept ++ owned)))
        cell pending source →
      ResetCellFact frame (t :: (reuseStoredLocals rest ++ (kept ++ owned))) cell (value :: pending)
        later ∧ CertiLean.Source.Ownership.Invariant.PresentValue source value) :
    ReuseCellFact frame owned kept keptIndices t cell next later :=
  ReuseCellsFact.objectSetWith holds store step

/-- **A store of a local into the reuse cell at open enclosing cells.** On the fast arm of a reuse
switch at the reuse cell `cell` while the reuse cells `cells` of enclosing reset blocks are open,
the next store `oset t[index] := y` of the local `y` keeps the fact on the rest of the stores, for
every frame, lists of owned and kept locals, kept indices, token, cell, list of cells, index, rest
and state, when the value of `y` names none of `cells`: that value becomes pending
(`ResetCellsFact.objectSet`), and it is present since `y` is owned and the store writes an object
(`ReuseCellsFact.objectSetWith`). -/
theorem ReuseCellsFact.objectSet {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t valueId : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address} {index : Nat}
    {next : Code .impure} {source later : CertiLean.Runtime.State}
    {value : CertiLean.Runtime.Value}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells
      (.oset t index (.fvar valueId) next) source)
    (read : source.read valueId = some value)
    (away : ∀ other ∈ cells, value ≠ .heap other)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later) :
    ReuseCellsFact frame owned kept keptIndices t cell cells next later :=
  holds.objectSetWith store fun rest pending token cellFact => by
    have cellFact : ResetCellsFact frame
        (t :: valueId :: (reuseStoredLocals rest ++ (kept ++ owned))) (cell :: cells) pending
        source :=
      cellFact
    refine ⟨cellFact.objectSet token read away store, ?_⟩
    have isObject : value.IsObject := by
      cases store with
      | constructor _ _ _ isObject => exact isObject
    cases value with
    | tagged => trivial
    | scalar => exact isObject.elim
    | heap address =>
      exact cellFact.live address (List.mem_append_left _
        (List.mem_filterMap.mpr ⟨valueId, List.mem_cons_of_mem _ List.mem_cons_self, read⟩))

/-- **A store of a local into the reuse cell.** On the fast arm of a reuse switch at the reuse cell
`cell`, the next store `oset t[index] := y` of the local `y` keeps the fact on the rest of the
stores, for every frame, lists of owned and kept locals, kept indices, token, cell, index, rest
and state: the value of `y` becomes pending (`ResetCellFact.objectSet`), and it is present since
`y` is owned and the store writes an object (`ReuseCellFact.objectSetWith`). -/
theorem ReuseCellFact.objectSet {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t valueId : FVarId}
    {cell : CertiLean.Runtime.Address} {index : Nat} {next : Code .impure}
    {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : ReuseCellFact frame owned kept keptIndices t cell
      (.oset t index (.fvar valueId) next) source)
    (read : source.read valueId = some value)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index value source later) :
    ReuseCellFact frame owned kept keptIndices t cell next later :=
  ReuseCellsFact.objectSet holds read (fun _ member => absurd member List.not_mem_nil) store

/-- **A store of the erased value into the reuse cell at open enclosing cells.** On the fast arm
of a reuse switch at the reuse cell `cell` while the reuse cells `cells` of enclosing reset blocks
are open, the next store `oset t[index] := ◾` keeps the fact on the rest of the stores, for every
frame, lists of owned and kept locals, kept indices, token, cell, list of cells, index, rest and
state: the erased value becomes pending (`ResetCellsFact.pendTagged`,
`ResetCellsFact.storeField`) and a tagged value is present (`ReuseCellsFact.objectSetWith`). -/
theorem ReuseCellsFact.objectSetErased {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address} {index : Nat}
    {next : Code .impure} {source later : CertiLean.Runtime.State}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells
      (.oset t index .erased next) source)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index CertiLean.Runtime.Value.erased
      source later) :
    ReuseCellsFact frame owned kept keptIndices t cell cells next later :=
  holds.objectSetWith store fun _ _ _ cellFact =>
    ⟨(cellFact.pendTagged 0).storeField List.mem_cons_self store, True.intro⟩

/-- **A store of the erased value into the reuse cell.** On the fast arm of a reuse switch at the
reuse cell `cell`, the next store `oset t[index] := ◾` keeps the fact on the rest of the stores, for
every frame, lists of owned and kept locals, kept indices, token, cell, index, rest and state: the
erased value becomes pending (`ResetCellFact.pendTagged`, `ResetCellFact.storeField`) and a tagged
value is present (`ReuseCellFact.objectSetWith`). -/
theorem ReuseCellFact.objectSetErased {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {index : Nat} {next : Code .impure}
    {source later : CertiLean.Runtime.State}
    (holds : ReuseCellFact frame owned kept keptIndices t cell (.oset t index .erased next) source)
    (store : CertiLean.Runtime.ObjectSet (.heap cell) index CertiLean.Runtime.Value.erased
      source later) :
    ReuseCellFact frame owned kept keptIndices t cell next later :=
  ReuseCellsFact.objectSetErased holds store

/-- **A tag set on the reuse cell at open enclosing cells.** On the fast arm of a reuse switch at
the reuse cell `cell` while the reuse cells `cells` of enclosing reset blocks are open, the step
`setTag t tag` keeps the fact, for every frame, lists of owned and kept locals, kept indices, token,
cell, list of cells, rest of the stores, tag and state: the payload of the cell stays
(`ResetCellsFact.setTag`), and replacing the cell keeps every present object present. -/
theorem ReuseCellsFact.setTag {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address}
    {code : Code .impure} {tag : Nat} {source later : CertiLean.Runtime.State}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells code source)
    (set : CertiLean.Runtime.SetTag (.heap cell) tag source later) :
    ReuseCellsFact frame owned kept keptIndices t cell cells code later := by
  obtain ⟨fuel, stores, target, done, fields, pending, parsed, token,
    ⟨object, usizeFields, scalarBytes, lookup, payload⟩, positions, cellFact, present⟩ := holds
  have stepped := cellFact.setTag List.mem_cons_self set
  obtain rfl : later = source.replaceObject cell (object.withTag tag) := by
    cases set with
    | constructor foundLookup _ =>
      rw [lookup] at foundLookup
      cases foundLookup
      rfl
  have reads : (source.replaceObject cell (object.withTag tag)).read = source.read :=
    funext fun fvarId => CertiLean.Runtime.State.replaceObject_read _ _ _ fvarId
  refine ⟨fuel, stores, target, done, fields, pending, parsed, token,
    ⟨object.withTag tag, usizeFields, scalarBytes, CertiLean.Runtime.Heap.insert_self _ _ _,
      payload⟩, ?_, stepped, ?_⟩
  · rw [reads]
    exact positions
  · rw [reads]
    exact fun member inList => CertiLean.Source.Ownership.Invariant.PresentValue.mono
      (fun _ found => source.replaceObject_isSome cell _ found) (present member inList)

/-- **A tag set on the reuse cell.** On the fast arm of a reuse switch at the reuse cell `cell`, the
step `setTag t tag` keeps the fact, for every frame, lists of owned and kept locals, kept indices,
token, cell, rest of the stores, tag and state: the payload of the cell stays
(`ResetCellFact.setTag`), and replacing the cell keeps every present object present. -/
theorem ReuseCellFact.setTag {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {code : Code .impure} {tag : Nat}
    {source later : CertiLean.Runtime.State}
    (holds : ReuseCellFact frame owned kept keptIndices t cell code source)
    (set : CertiLean.Runtime.SetTag (.heap cell) tag source later) :
    ReuseCellFact frame owned kept keptIndices t cell code later :=
  ReuseCellsFact.setTag holds set

/-- **The end of the stores at open enclosing cells.** At the jump `jmp r t` that ends the fast arm
of a reuse switch while the reuse cells `cells` of enclosing reset blocks are open, the fact gives
the fast-arm fact at `cells` of the token and the other owned locals, for every frame, lists of
owned and kept locals, kept indices, token, cell, list of cells, jump and state, when `cell` is not
one of `cells` and the token, the other owned locals and the frame own the counts of `cells`: the
stores are all made, so the fields of the cell are, up to order, the pending values and the values
of `kept` (`FieldPositions.perm`), and `ResetCellsFact.releaseCell` counts the edges of the cell
again. -/
theorem ReuseCellsFact.toCellsFact {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t target : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address}
    {args : Array (Arg .impure)} {state : CertiLean.Runtime.State}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells (.jmp target args) state)
    (fresh : cell ∉ cells)
    (owners : state.CellsOwnedBy cells ((t :: owned).filterMap state.read ++ frame)) :
    ResetCellsFact frame (t :: owned) cells [] state := by
  obtain ⟨fuel, stores, target', done, fields, pending, parsed, -,
    ⟨object, usizeFields, scalarBytes, lookup, payload⟩, positions, cellFact, present⟩ := holds
  obtain rfl : stores = [] := by
    cases fuel with
    | zero => simp [Source.Ownership.storedFields] at parsed
    | succ fuel =>
      rcases Source.Ownership.storedFields_succ_eq_some parsed with
        ⟨_, _, _, _, same, -, -⟩ | ⟨_, -, -, empty⟩
      · cases same
      · exact empty
  have cellFact :
      ResetCellsFact frame (t :: (kept ++ owned)) (cell :: cells) pending state := cellFact
  have positions : FieldPositions fields [] done keptIndices pending
      (kept.filterMap state.read) := positions
  have split := positions.perm
  have reordered :=
    (List.perm_middle (a := t) (l₁ := kept) (l₂ := owned)).symm.filterMap state.read
  exact (cellFact.perm reordered).releaseCell (moved := kept) lookup (by rw [payload]; rfl)
    split (fun value member => present value (split.subset member)) fresh owners

/-- **The end of the stores.** At the jump `jmp r t` that ends the fast arm of a reuse switch, the
fact gives the covered fact of the token and the other owned locals, for every frame, lists of
owned and kept locals, kept indices, token, cell, jump and state: `ReuseCellsFact.toCellsFact` at
no open cell of an enclosing reset block. -/
theorem ReuseCellFact.toCoveredFact {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t target : FVarId}
    {cell : CertiLean.Runtime.Address} {args : Array (Arg .impure)}
    {state : CertiLean.Runtime.State}
    (holds : ReuseCellFact frame owned kept keptIndices t cell (.jmp target args) state) :
    CoveredFact frame (t :: owned) state :=
  ResetCellsFact.nil_iff.mp
    (ReuseCellsFact.toCellsFact holds List.not_mem_nil
      fun _ member => absurd member List.not_mem_nil)

/-- The shape of the rest of the fast arm under `ReuseCellsFact`: an object store into the token or
the jump, for every frame, lists of owned and kept locals, kept indices, token, cell, list of open
cells, code and state (`Source.Ownership.storedFields_succ_eq_some`). -/
theorem ReuseCellsFact.shape {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    {keptIndices : List Nat} {t : FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {code : Code .impure}
    {state : CertiLean.Runtime.State}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells code state) :
    (∃ index argument next, code = .oset t index argument next) ∨
      ∃ target args, code = .jmp target args := by
  obtain ⟨fuel, _, _, _, _, _, parsed, -⟩ := holds
  cases fuel with
  | zero => simp [Source.Ownership.storedFields] at parsed
  | succ fuel =>
    rcases Source.Ownership.storedFields_succ_eq_some parsed with
      ⟨index, argument, next, -, same, -⟩ | ⟨args, same, -⟩
    · exact .inl ⟨index, argument, next, same⟩
    · exact .inr ⟨_, args, same⟩

/-- `reuseArmFact fast slow code state`: the arm fact of a reuse switch, read off the code of the
arm. It is `slow` at the allocation `let` that starts the slow arm, `fast` at the rest of a fast arm
after its `setTag`, and `fast` at every other code. -/
def reuseArmFact (fast slow : Code .impure → CertiLean.Runtime.State → Prop) :
    Code .impure → CertiLean.Runtime.State → Prop
  | .let declaration next => slow (.let declaration next)
  | .setTag _ _ next _ => fast next
  | code => fast code

/-- `ReuseCellsFact` at the rest of a fast arm is the arm fact `reuseArmFact` there, for every list
of open cells and slow fact: the rest is an object store or the jump (`ReuseCellsFact.shape`). -/
theorem ReuseCellsFact.reuseArmFact {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address}
    {slow : Code .impure → CertiLean.Runtime.State → Prop} {code : Code .impure}
    {state : CertiLean.Runtime.State}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells code state) :
    reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow code state := by
  rcases holds.shape with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact holds

/-- The token of `ReuseCellsFact` is counted (`State.CountedAt`), for every frame, lists of owned
and kept locals, kept indices, token, cell, list of open cells, code and state: it reads the reuse
cell, whose object has the exclusive count `.singleThreaded 1` (`ResetCellsFact.exclusive`). -/
theorem ReuseCellsFact.countedAt {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {code : Code .impure}
    {state : CertiLean.Runtime.State}
    (holds : ReuseCellsFact frame owned kept keptIndices t cell cells code state) :
    state.CountedAt t := by
  obtain ⟨_, _, _, _, _, _, _, token, -, -, cellFact, -⟩ := holds
  intro address read object lookup uncounted
  rw [token] at read
  cases read
  obtain ⟨found, foundLookup, references⟩ := cellFact.exclusive _ List.mem_cons_self
  rw [lookup] at foundLookup
  cases foundLookup
  rw [references] at uncounted
  cases uncounted

/-- **The tag step of the reuse arms.** The arm fact at `setTag t tag; code` gives the arm fact at
`code` after the tag is set on the value of `t`, for every frame, lists of owned and kept locals,
kept indices, token, cell, list of open cells, slow fact, tag, code, states and value
(`ReuseCellsFact.setTag`): the `tagged` premise of `countedReuseSwitchTailRecursive`. -/
theorem reuseArmFact_setTag {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    {keptIndices : List Nat} {t : FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address}
    {slow : Code .impure → CertiLean.Runtime.State → Prop} {tag : Nat} {code : Code .impure}
    {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value}
    (holds : reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow
      (.setTag t tag code) source)
    (read : source.read t = some value)
    (set : CertiLean.Runtime.SetTag value tag source later) :
    reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow code later := by
  have holds : ReuseCellsFact frame owned kept keptIndices t cell cells code source := holds
  rcases id holds with ⟨-, -, -, -, -, -, -, token, -⟩
  rw [token] at read
  cases read
  exact (holds.setTag set).reuseArmFact

/-- **The store steps of the reuse arms.** The arm fact at `oset t[index] := y; next` gives the
arm fact at `next` after the store of the value of the local `y`, for every frame, lists of owned
and kept locals, kept indices, token, cell, list of open cells, slow fact, index, local, rest,
states and values, when the value of `y` names none of the open cells (`away`)
(`ReuseCellsFact.objectSet`): the `stored` premise of `countedReuseSwitchTailRecursive`. -/
theorem reuseArmFact_objectSet {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t valueId : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address}
    {slow : Code .impure → CertiLean.Runtime.State → Prop} {index : Nat} {next : Code .impure}
    {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
    (holds : reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow
      (.oset t index (.fvar valueId) next) source)
    (read : source.read t = some object) (valueRead : source.read valueId = some value)
    (away : ∀ other ∈ cells, value ≠ .heap other)
    (store : CertiLean.Runtime.ObjectSet object index value source later) :
    reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow next later := by
  have holds : ReuseCellsFact frame owned kept keptIndices t cell cells
      (.oset t index (.fvar valueId) next) source := holds
  rcases id holds with ⟨-, -, -, -, -, -, -, token, -⟩
  rw [token] at read
  cases read
  exact (holds.objectSet valueRead away store).reuseArmFact

/-- The same step for the store `oset t[index] := ◾` of the erased value, for every list of open
cells (`ReuseCellsFact.objectSetErased`): the `storedErased` premise of
`countedReuseSwitchTailRecursive`. -/
theorem reuseArmFact_objectSetErased {frame : List CertiLean.Runtime.Value}
    {owned kept : List FVarId} {keptIndices : List Nat} {t : FVarId}
    {cell : CertiLean.Runtime.Address} {cells : List CertiLean.Runtime.Address}
    {slow : Code .impure → CertiLean.Runtime.State → Prop} {index : Nat} {next : Code .impure}
    {source later : CertiLean.Runtime.State} {object : CertiLean.Runtime.Value}
    (holds : reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow
      (.oset t index .erased next) source)
    (read : source.read t = some object)
    (store : CertiLean.Runtime.ObjectSet object index .erased source later) :
    reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow next later := by
  have holds : ReuseCellsFact frame owned kept keptIndices t cell cells
      (.oset t index .erased next) source := holds
  rcases id holds with ⟨-, -, -, -, -, -, -, token, -⟩
  rw [token] at read
  cases read
  exact (holds.objectSetErased store).reuseArmFact

/-- **The arm that the flag selects.** For the reuse switch `rsw` that `reuseSwitchOf? fuel t`
reads from `alternatives`, the arm `code` that the tag `tag` selects satisfies the arm fact
`reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow`, for every frame,
list of owned and kept locals, list of kept indices, cell, list of open cells, slow fact, tag and
state, when the fast fact holds at every rest of the fast arm that parses as the stores of `rsw`
for the tag `0` (`fast`) and the slow fact holds at the allocation of `rsw` for the tag `1`
(`slowArm`): the tag `0` selects the fast arm, with or without its `setTag t`, the tag `1` the
slow arm, and no other tag selects an arm. -/
theorem reuseArmFact_select {frame : List CertiLean.Runtime.Value} {owned kept : List FVarId}
    {keptIndices : List Nat} {t : FVarId} {cell : CertiLean.Runtime.Address}
    {cells : List CertiLean.Runtime.Address} {fuel tag : Nat}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch}
    {slow : Code .impure → CertiLean.Runtime.State → Prop} {source : CertiLean.Runtime.State}
    {code : Code .impure}
    (reuseSwitch : Source.Ownership.reuseSwitchOf? fuel t alternatives = some rsw)
    (fast : tag = 0 → ∀ next, Source.Ownership.storedFields t fuel next =
      some (rsw.stores, rsw.target) →
        ReuseCellsFact frame owned kept keptIndices t cell cells next source)
    (slowArm : tag = 1 → ∀ next, slow (.let rsw.alloc next) source)
    (selected : selectAlt? tag alternatives = some code) :
    reuseArmFact (ReuseCellsFact frame owned kept keptIndices t cell cells) slow code source := by
  obtain ⟨fastInfo, slowInfo, fastCode, next, -, rfl, fastIndex, slowIndex, fastShape, -⟩ :=
    Source.Ownership.reuseSwitchOf?_eq_some reuseSwitch
  by_cases first : tag = 0
  · subst first
    simp [selectAlt?, findCtorBody?, fastIndex] at selected
    subst selected
    rcases fastShape with ⟨_, rest, rfl, -, parsed⟩ | ⟨-, parsed⟩
    · exact fast rfl rest parsed
    · exact (fast rfl fastCode parsed).reuseArmFact
  · by_cases second : tag = 1
    · subst second
      simp [selectAlt?, findCtorBody?, fastIndex, slowIndex] at selected
      subst selected
      exact slowArm rfl next
    · simp [selectAlt?, findCtorBody?, findDefaultBody?, fastIndex, slowIndex, Ne.symm first,
        Ne.symm second] at selected

namespace JumpStructuralEnvironment

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block.** Under lexical entries anchored at `root` and before the Clight tail
`clightTail`, every join declaration `jp resetjp t f := del t; rest` (`value`, `params`) whose
continuation `next` is a switch that `resetSwitchOf?` reads (`sw`, with the origin `x`, the check
`c`, the projections `released` and the incremented locals `masked`) has a counted simulation
from the headroom `headroom + masked.length` at the fact `CoveredFact frame (x :: owned)` and
`ResetSplit x released masked`, for every frame and list of owned locals, when the arms of the
switch are typed (`typed`), `c` is a byte (`declarationType`, `discriminantType`), no projected
local has the name of `x` or of a local of `masked ++ x :: owned` (`releasedFresh`), no local of
`masked ++ owned` has the name of `c` (`checkFresh`), the names of `t` and `f` differ from each
other and from `masked ++ x :: owned`, `rest` emits no join point (`restJoins`), and `rest` has a
counted simulation at `CoveredFact frame (masked ++ owned)` from `headroom`, under the join
environment that contains the declaration, from unanchored located entries at the Clight tail
`[]` and under every continuation with the call continuation of `executionContinuation`
(`restRecursive`): the `jp` step, the switch (`countedResetSwitchRecursive`; the observation
writes `c`, which keeps both facts), the fast arm (`countedResetFastArmRecursive`, entered at
`ResetArmFact` by `ResetArmFact.of_exclusiveLive` with the locals `masked` kept, its `rest` at the
raised headroom by `CountsReady.mono`) and the slow arm (`countedResetSlowArmRecursive`). The
projection identifiers are those of the generated inline header (`projection_eq`).
-/
theorem countedCoveredResetJoinRecursive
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
    {ids : DataRuntimeHeaderClight.Identifiers}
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
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (deleteHeader :
      DeleteHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure} {rest : Code .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value : decl.value = .del token.fvarId rest)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (restJoins : Direct.emitJoinPoints directContext rest = .ok [])
    (restRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          CountedLocatedRecursiveWith program runtime primitives ids.release.projection
            directContext lowered functionContinuation bodyContinuation targetLocals
            rootAllocation reserved rootMemory (sourceJoins.insert decl) sourceResult
            resultRelation headroom (CoveredFact frame (sw.masked ++ owned)) rest) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + sw.masked.length)
      (fun source => CoveredFact frame (sw.origin :: owned) source ∧
        ResetSplit sw.origin sw.released sw.masked source)
      (.jp decl next) root clightTail := by
  obtain ⟨_, _, _, _, _, _, _, names, _⟩ := Source.Ownership.resetSwitchOf?_shape switch
  -- Every jump of an arm selects `decl` in the extended join environment.
  have selected :
      ∀ {declaration : FunDecl .impure},
        sourceJoins.insert decl decl.fvarId = some declaration → declaration = decl := by
    intro declaration lookup
    have found : sourceJoins.insert decl decl.fvarId = some decl := by simp [JoinEnv.insert]
    exact Option.some.inj (lookup.symm.trans found)
  have body :
      ∀ {declaration : FunDecl .impure},
        sourceJoins.insert decl decl.fvarId = some declaration →
          declaration.value = .del token.fvarId rest := fun lookup => by
    obtain rfl := selected lookup
    exact value
  have bodyParams :
      ∀ {declaration : FunDecl .impure},
        sourceJoins.insert decl decl.fvarId = some declaration →
          declaration.params.toList = [token, flag] := fun lookup => by
    obtain rfl := selected lookup
    exact params
  have later :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation =
            (ClightSemantics.Continuation.afterSourceSeq clightTail
              executionContinuation).callContinuation →
          bodyContinuation.callContinuation = executionContinuation.callContinuation :=
    fun same => same.trans
      (ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail _)
  have slowMember :
      ∀ {other : FVarId}, other ∈ sw.masked ++ owned → other ∈ sw.masked ++ sw.origin :: owned := by
    intro other member
    rcases List.mem_append.mp member with masked | rest
    · exact List.mem_append_left _ masked
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ rest)
  refine CountedLocatedRecursiveWith.joinPoint ?_
  refine LocatedEntryRelation.countedResetSwitchRecursive
    (keptFact := fun source => CoveredFact frame (sw.origin :: owned) source ∧
      ResetSplit sw.origin sw.released sw.masked source)
    switch checkedProgramInput exclusive objectLayout namesNodup functionNames compatibility
    declarationType discriminantType (fun holds => ?_) (fun holds _ _ => ?_)
    (fun {code} alternative parsed => ?_) (fun parsed => ?_)
  · -- The object of `x` is the constructor of the split.
    intro address object read lookup
    obtain ⟨cell, cellObject, fields, usizeFields, scalarBytes, cellRead, cellLookup, payload, -⟩ :=
      holds.2
    have same : address = cell :=
      CertiLean.Runtime.Value.heap.inj (Option.some.inj (read.symm.trans cellRead))
    subst same
    obtain rfl := Option.some.inj (lookup.symm.trans cellLookup)
    exact ⟨fields, usizeFields, scalarBytes, payload⟩
  · -- The observation writes `c`, whose name no owned local, `x` or local of `masked` has.
    have originFresh : sw.origin.name ≠ sw.check.name := fun same =>
      names (congrArg FVarId.mk same)
    refine ⟨⟨holds.1.1.write ?_, holds.1.2.1.write _ _, holds.1.2.2.write _ _⟩,
      holds.2.write originFresh fun other member => checkFresh other
        (List.mem_append_left _ member)⟩
    intro other member
    rcases List.mem_cons.mp member with rfl | member
    · exact originFresh
    · exact checkFresh other (List.mem_append_right _ member)
  · -- The fast arm, entered at the arm fact with the locals `masked` kept.
    have lift :
        ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
          bodyContinuation.callContinuation =
              (ClightSemantics.Continuation.afterSourceSeq clightTail
                executionContinuation).callContinuation →
            CountedLocatedRecursiveWith program runtime primitives
              Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
              functionContinuation bodyContinuation targetLocals rootAllocation reserved
              rootMemory (sourceJoins.insert decl) sourceResult resultRelation
              (headroom + sw.masked.length) (CoveredFact frame (sw.masked ++ owned)) rest := by
      intro bodyContinuation same
      rw [← projection_eq]
      intro valid avoids below unreserved _ _ _ _ _ located counts holds
      exact restRecursive (later same) valid avoids below unreserved located
        (counts.mono (Nat.le_add_right headroom sw.masked.length)) holds
    have entry :
        ∀ {source : CertiLean.Runtime.State},
          (CoveredFact frame (sw.origin :: owned) source ∧
            ResetSplit sw.origin sw.released sw.masked source) →
          CertiLean.Runtime.ExclusiveLive sw.origin source →
            ∃ cell fields, ResetArmFact frame (sw.masked ++ sw.origin :: owned) sw.origin cell
              fields decl.fvarId sw.check code source := by
      intro source holds live
      obtain ⟨cell, object, fields, usizeFields, scalarBytes, read, lookup, payload, split⟩ :=
        holds.2
      exact ⟨cell, ResetArmFact.of_exclusiveLive holds.1 live read lookup parsed
        (alternative.typed typed) releasedFresh fun found => by
          rw [payload] at found
          cases found
          exact split⟩
    have arm := countedResetFastArmRecursive (root := root) (frame := frame) (owned := owned)
      (kept := sw.masked) (headroom := headroom + sw.masked.length)
      (executionContinuation :=
        ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
      certificate composites_eq includes decrementRefinement checkedProgramInput decrementHeader
      deleteHeader functionNames compatibility argumentsEnvironment header
      (by rw [← projection_eq]; exact structural) body bodyParams tokenFresh flagFresh distinct
      restJoins lift parsed entry
    rw [← projection_eq] at arm
    intro valid avoids below unreserved _ _ _ _ _ located counts holds
    exact arm valid avoids below unreserved located counts ⟨holds.1, holds.2.1⟩
  · -- The slow arm, from the covered fact alone.
    have arm := countedResetSlowArmRecursive (root := root) (frame := frame) (owned := owned)
      (headroom := headroom)
      (executionContinuation :=
        ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
      includes decrementRefinement checkedProgramInput incrementHeader decrementHeader
      deleteHeader directTarget functionNames argumentsEnvironment header structural body
      bodyParams (fun other member => tokenFresh other (slowMember member))
      (fun other member => flagFresh other (slowMember member)) distinct restJoins
      (fun same => restRecursive (later same)) parsed
    intro valid avoids below unreserved _ _ _ _ _ located counts holds
    exact arm valid avoids below unreserved located counts holds.1.1

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
