/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Cell.Rename

/-!
# The two ends of a run renamed away from a cell

* `compact_skip_image`: for every state at `CellOut` with no local at the cell, the state without
  the cell is the image of the compact state by `skipAddress cell`, through
  `State.HeapRenamedOn`: the start of a renamed run and its end with no step in between.
* `compact_literal_step`: one step at the start of a renamed run: every literal from the state
  without the cell has its renamed result from the compact state, and the two states after it are
  still related.
* `compact_decrement_step`: the same for every decrement of a value other than `.heap cell`,
  through the release worklist.
* `compact_call_step`: the same for every call of a modeled extern on arguments other than
  `.heap cell`.
* `compact_store_step`: the same for every object-field store of a value other than `.heap cell`
  into a target other than `.heap cell`.
* `compact_let_step`: the same for every let value, with the modeled externs as calls.
* `compact_run`: every returning run, with the modeled externs as calls, from the state without
  the cell to its end.
* `compact_closed_call`: every call of `prims.closeCallsAt globals P`, for every program `P`, on
  arguments other than `.heap cell`.
-/

open CertiLean.Runtime

namespace CertiLeanTest.Heap.CellRename

/-- The start and the end of a renamed run meet with no step in between, for every state at
`CellOut` with no local at the cell. -/
theorem compact_skip_image {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell)) :
    State.HeapRenamed (skipAddress cell) ((state.eraseObject cell).compactCell cell)
      (state.eraseObject cell) :=
  (out.heapRenamedOn_compactCell locals).heapRenamed_skipAddress out.cell_lt

/-- A literal from the state without the cell runs from the compact state to the renamed result,
and keeps the relation, for every state at `CellOut` with no local at the cell and every literal. -/
theorem compact_literal_step {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {literal : Lean.Compiler.LCNF.LitValue} {after : State} {result : Value}
    (step : LiteralEvaluation CertiLean.RuntimeLimits.lean64 literal (state.eraseObject cell)
      after result) :
    ∃ compactAfter, LiteralEvaluation CertiLean.RuntimeLimits.lean64 literal
        ((state.eraseObject cell).compactCell cell) compactAfter
        (result.rename (compactAddress cell)) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) after compactAfter := by
  obtain ⟨compactAfter, run, renamed, _⟩ :=
    LiteralEvaluation.heapRenames CertiLean.RuntimeLimits.lean64 literal
      (out.heapRenamedOn_compactCell locals) (values := []) nofun step
  exact ⟨compactAfter, run, renamed⟩

/-- A decrement from the state without the cell runs from the compact state on the renamed value
and keeps the relation, for every state at `CellOut` with no local at the cell, every value other
than `.heap cell`, every count and flags. -/
theorem compact_decrement_step {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {value : Value} (other : value ≠ .heap cell) {count : Nat} {check persistent : Bool}
    {objects : Option Nat} {after : State}
    (step : ReferenceDecrement value count check persistent objects (state.eraseObject cell)
      after) :
    ∃ compactAfter, ReferenceDecrement (value.rename (compactAddress cell)) count check
        persistent objects ((state.eraseObject cell).compactCell cell) compactAfter ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) after compactAfter :=
  referenceDecrement_heapRenames count check persistent objects
    (out.heapRenamedOn_compactCell locals) (Value.supportIn_ne other) step

/-- A call of a modeled extern from the state without the cell runs from the compact state on the
renamed arguments to the renamed result and keeps the relation, for every state at `CellOut` with
no local at the cell, every extern and all arguments other than `.heap cell`. -/
theorem compact_call_step {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {name : Lean.Name} {values : List Value} (other : ∀ value ∈ values, value ≠ .heap cell)
    {after : State} {result : Value}
    (step : CertiLean.Source.Model.Prim name values (state.eraseObject cell) after result) :
    ∃ compactAfter, CertiLean.Source.Model.Prim name
        (values.map (Value.rename (compactAddress cell)))
        ((state.eraseObject cell).compactCell cell) compactAfter
        (result.rename (compactAddress cell)) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) after compactAfter := by
  obtain ⟨compactAfter, run, renamed, _⟩ :=
    CertiLean.Source.Model.Prim.heapRenames name (out.heapRenamedOn_compactCell locals)
      (fun value member => Value.supportIn_ne (other value member)) step
  exact ⟨compactAfter, run, renamed⟩

/-- An object-field store from the state without the cell runs from the compact state on the
renamed target and value and keeps the relation, for every state at `CellOut` with no local at
the cell, every index, and a target and a value other than `.heap cell`. -/
theorem compact_store_step {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {target value : Value} (otherTarget : target ≠ .heap cell) (otherValue : value ≠ .heap cell)
    {index : Nat} {after : State}
    (step : ObjectSet target index value (state.eraseObject cell) after) :
    ∃ compactAfter, ObjectSet (target.rename (compactAddress cell)) index
        (value.rename (compactAddress cell)) ((state.eraseObject cell).compactCell cell)
        compactAfter ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) after compactAfter :=
  ObjectSet.heapRenamedOn (out.heapRenamedOn_compactCell locals) (Value.supportIn_ne otherTarget)
    (Value.supportIn_ne otherValue) step

/-- A let from the state without the cell runs from the compact state to the renamed result and
keeps the relation, for every state at `CellOut` with no local at the cell, every arities of the
partial applications and every let value, with the modeled externs as calls. -/
theorem compact_let_step (globals : CertiLean.GlobalInfo) {state : State} {cell : Address}
    {object : HeapObject} (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {type : Lean.Expr} {value : Lean.Compiler.LCNF.LetValue .impure} {after : State}
    {result : Value}
    (step : CertiLean.EvalLet (CertiLean.Source.withCall
        (model (CertiLean.Source.Model.prims.withPartialApply globals))
        CertiLean.Source.Model.Prim) (state.eraseObject cell) type value after result) :
    ∃ compactAfter, CertiLean.EvalLet (CertiLean.Source.withCall
        (model (CertiLean.Source.Model.prims.withPartialApply globals))
        CertiLean.Source.Model.Prim) ((state.eraseObject cell).compactCell cell) type value
        compactAfter (result.rename (compactAddress cell)) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) after compactAfter := by
  obtain ⟨compactAfter, run, renamed, _⟩ :=
    EvalLet.heapRenamedOn (CertiLean.Source.Model.prims_letHeapRenaming globals)
      CertiLean.Source.Model.Prim.heapRenames (out.heapRenamedOn_compactCell locals) step
  exact ⟨compactAfter, run, renamed⟩

/-- A returning run from the state without the cell runs from the compact state to the renamed
result and ends in a related state, for every state at `CellOut` with no local at the cell,
every code and join points, with the modeled externs as calls. -/
theorem compact_run (globals : CertiLean.GlobalInfo) {state : State} {cell : Address}
    {object : HeapObject} (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell)) {joins : CertiLean.JoinEnv}
    {code : Lean.Compiler.LCNF.Code .impure} {result : Value} {final : State}
    (run : CertiLean.Exec (CertiLean.Source.withCall
        (model (CertiLean.Source.Model.prims.withPartialApply globals))
        CertiLean.Source.Model.Prim) joins (state.eraseObject cell) code
        (.returned result final)) :
    ∃ compactFinal, CertiLean.Exec (CertiLean.Source.withCall
        (model (CertiLean.Source.Model.prims.withPartialApply globals))
        CertiLean.Source.Model.Prim) joins ((state.eraseObject cell).compactCell cell) code
        (.returned (result.rename (compactAddress cell)) compactFinal) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) final compactFinal := by
  obtain ⟨compactFinal, run', renamed, _⟩ :=
    Exec.heapRenamedOn (CertiLean.Source.Model.prims_letHeapRenaming globals)
      (CertiLean.Source.Model.prims_referenceEffectHeapRenaming globals)
      CertiLean.Source.Model.Prim.heapRenames run rfl (out.heapRenamedOn_compactCell locals)
  exact ⟨compactFinal, run', renamed⟩

/-- A closed call of a program from the state without the cell runs from the compact state on the
renamed arguments to the renamed result and keeps the relation, for every program, every arities
of the partial applications, every state at `CellOut` with no local at the cell, every callee and
all arguments other than `.heap cell`. -/
theorem compact_closed_call (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) {state : State} {cell : Address}
    {object : HeapObject} (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {callee : Lean.Name} {values : List Value} (other : ∀ value ∈ values, value ≠ .heap cell)
    {after : State} {result : Value}
    (step : (CertiLean.Source.Model.prims.closeCallsAt globals P).call callee values
      (state.eraseObject cell) after result) :
    ∃ compactAfter, (CertiLean.Source.Model.prims.closeCallsAt globals P).call callee
        (values.map (Value.rename (compactAddress cell)))
        ((state.eraseObject cell).compactCell cell) compactAfter
        (result.rename (compactAddress cell)) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) after compactAfter := by
  obtain ⟨compactAfter, run, renamed, _⟩ :=
    CertiLean.Source.Model.prims_closeCallsAt_heapRenames globals P callee
      (out.heapRenamedOn_compactCell locals)
      (fun value member => Value.supportIn_ne (other value member)) step
  exact ⟨compactAfter, run, renamed⟩

/-- A closed call of a program from a state at `CellOut` runs from the compact state on the
renamed arguments to the renamed result, and its outcome is the outcome without the cell, related
to the compact outcome, with the object put back, for every program, every arities of the partial
applications, every state at `CellOut` with no local at the cell, every callee and all arguments
other than `.heap cell`. -/
theorem compact_call_beside (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) {state : State} {cell : Address}
    {object : HeapObject} (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {callee : Lean.Name} {values : List Value} (other : ∀ value ∈ values, value ≠ .heap cell)
    {after : State} {result : Value}
    (step : (CertiLean.Source.Model.prims.closeCallsAt globals P).call callee values state
      after result) :
    ∃ erasedAfter compactAfter, (CertiLean.Source.Model.prims.closeCallsAt globals P).call
        callee (values.map (Value.rename (compactAddress cell)))
        ((state.eraseObject cell).compactCell cell) compactAfter
        (result.rename (compactAddress cell)) ∧
      State.HeapRenamedOn (compactAddress cell) (· ≠ cell) erasedAfter compactAfter ∧
      after = { erasedAfter with heap := erasedAfter.heap.insert cell object } := by
  obtain ⟨erasedAfter, compactAfter, run, renamed, _, _, _, restored⟩ :=
    CertiLean.Source.Model.prims_closeCallsAt_compactCall globals P out locals other step
  exact ⟨erasedAfter, compactAfter, run, renamed, restored⟩

end CertiLeanTest.Heap.CellRename

#print axioms CertiLean.Runtime.State.CellOut.heapRenamedOn_compactCell
#print axioms CertiLean.Runtime.State.HeapRenamedOn.heapRenamed_skipAddress
#print axioms CertiLeanTest.Heap.CellRename.compact_skip_image
#print axioms CertiLean.Source.Model.prims_letHeapRenaming
#print axioms CertiLeanTest.Heap.CellRename.compact_literal_step
#print axioms CertiLean.Source.Model.prims_referenceEffectHeapRenaming
#print axioms CertiLeanTest.Heap.CellRename.compact_decrement_step
#print axioms CertiLean.Source.Model.Prim.heapRenames
#print axioms CertiLeanTest.Heap.CellRename.compact_call_step
#print axioms CertiLean.Runtime.ConstructorAllocation.heapRenames
#print axioms CertiLeanTest.Heap.CellRename.compact_store_step
#print axioms CertiLean.Runtime.EvalLet.heapRenamedOn
#print axioms CertiLeanTest.Heap.CellRename.compact_let_step
#print axioms CertiLean.Runtime.Exec.heapRenamedOn
#print axioms CertiLeanTest.Heap.CellRename.compact_run
#print axioms CertiLean.Source.Model.prims_closeCallsAt_heapRenames
#print axioms CertiLeanTest.Heap.CellRename.compact_closed_call
#print axioms CertiLean.Source.Model.prims_closeCallsAt_compactCall
#print axioms CertiLeanTest.Heap.CellRename.compact_call_beside
