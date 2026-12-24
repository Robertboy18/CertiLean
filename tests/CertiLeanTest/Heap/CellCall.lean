/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Cell.Call

/-!
# A counted C call beside a cell

* `counted_call_beside`: for every program, every arities of the partial applications, every
  C function, generated type, pair of headrooms, state at `CellOut` with no local at the cell,
  callee and arguments other than `.heap cell`: when every closed call of the callee from the
  compact state has a counted C run, so has every closed call from the state with the cell. The
  premise is about the compact state only, where the block of the cell is out of the world.
* `skip_strict`: `skipAddress` is strictly monotone at a pair of concrete addresses around the
  cell.
* `typed_of_rename`: the generated type of a renamed heap value at a concrete address and type.
-/

open CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CellCall

/-- Every closed call beside a cell at `CellOut` has a counted C run when every closed call of the
callee from the compact state has one, for every program, every arities of the partial
applications, every C function, generated type, pair of headrooms with less room after the
return, state at `CellOut` with no local at the cell, callee and arguments other than
`.heap cell`. -/
theorem counted_call_beside (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    {program runtime projectionIds function} {type : Lean.Expr}
    {headroom finalHeadroom : Nat} {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object)
    (locals : ∀ fvarId, state.read fvarId ≠ some (.heap cell))
    {callee : Lean.Name} {values : List Value} (other : ∀ value ∈ values, value ≠ .heap cell)
    (room : finalHeadroom ≤ headroom)
    (runs : ∀ arguments after result,
      (CertiLean.Source.Model.prims.closeCallsAt globals P).call callee arguments
        ((state.eraseObject cell).compactCell cell) after result →
      CountedClightCallRun program runtime projectionIds function (GeneratedValueType · type)
        headroom finalHeadroom arguments ((state.eraseObject cell).compactCell cell) after result)
    {after : State} {result : Value}
    (step : (CertiLean.Source.Model.prims.closeCallsAt globals P).call callee values state
      after result) :
    CountedClightCallRun program runtime projectionIds function (GeneratedValueType · type)
      headroom finalHeadroom values state after result := by
  obtain ⟨erased, compact, run, renamed, resultAway, _, grown, rfl⟩ :=
    CertiLean.Source.Model.prims_closeCallsAt_compactCall globals P out locals other step
  exact CountedClightCallRun.expandCell out other renamed grown resultAway room
    GeneratedValueType.of_rename (runs _ _ _ run)

/-- `skipAddress` is strictly monotone at the addresses `2 < 5` around the cell `3`. -/
theorem skip_strict : skipAddress 3 2 < skipAddress 3 5 := skipAddress_lt_skipAddress (by decide)

example : skipAddress 3 2 = 2 ∧ skipAddress 3 5 = 6 := by decide

/-- The generated type of the heap value at `7` renamed by `skipAddress 3` gives the generated
type of the heap value at `7`, at a type whose values are object pointers. -/
theorem typed_of_rename {type : Lean.Expr}
    (typed : GeneratedValueType ((Value.heap 7).rename (skipAddress 3)) type) :
    GeneratedValueType (.heap 7) type :=
  GeneratedValueType.of_rename typed

end CertiLeanTest.Heap.CellCall

#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.expandCell
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CountsReady.expandCell
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.BlockAllocation.ArgumentsRelation.compactCell
#print axioms CertiLeanTest.Heap.CellCall.counted_call_beside
#print axioms CertiLeanTest.Heap.CellCall.skip_strict
#print axioms CertiLeanTest.Heap.CellCall.typed_of_rename
