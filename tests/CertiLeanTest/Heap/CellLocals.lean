/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Cell.Locals

/-!
# Calls with any locals

* `usize_toNat_cleared`: the closed call of `USize.toNat` on the word `5`, for every program, every
  arities of the partial applications, heap and frontier, from a state whose locals all read
  `.tagged 1`, also runs from the state with no locals.
* `counted_call_any_locals`: for every program, every arities of the partial applications, every C
  function, generated type, pair of headrooms with less room after the return, state at `CellOut`
  (a local may read the cell), callee, arguments other than `.heap cell` and locals: when every
  closed call of the callee from the compact state with these locals has a counted C run, so has
  every closed call from the state with the cell.
-/

open CertiLean.Runtime
open CertiLean.CompCert.V318.Concrete.Runtime

namespace CertiLeanTest.Heap.CellLocals

/-- `USize.toNat 5` runs from the state with no locals as from a state whose locals read
`.tagged 1`, for every program, every arities of the partial applications, heap and frontier. -/
theorem usize_toNat_cleared (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure)) (heap : Heap) (next : Address) :
    (CertiLean.Source.Model.prims.closeCallsAt globals P).call ``USize.toNat
      [.scalar (.usize 5)] { locals := fun _ => none, heap, next }
      { locals := fun _ => none, heap, next } (.tagged 5) :=
  CertiLean.Source.Model.prims_closeCallsAt_ignoresLocals globals P
    (CertiLean.Source.closedCall_prim
      (CertiLean.Source.Model.Prim.usizeToNat (n := 5)
        (s := { locals := fun _ => some (.tagged 1), heap, next }) (by decide)))
    fun _ => none

/-- Every closed call beside a cell at `CellOut` has a counted C run when every closed call of
the callee from the compact state with the locals `locals` has one, for every program, every
arities of the partial applications, every C function, generated type, pair of headrooms with less
room after the return, state at `CellOut` (a local may read the cell), callee, arguments other
than `.heap cell` and locals. -/
theorem counted_call_any_locals (globals : CertiLean.GlobalInfo)
    (P : List (Lean.Compiler.LCNF.Decl .impure))
    {program runtime projectionIds function} {type : Lean.Expr}
    {headroom finalHeadroom : Nat} {state : State} {cell : Address} {object : HeapObject}
    (out : state.CellOut cell object)
    {callee : Lean.Name} {values : List Value} (other : ∀ value ∈ values, value ≠ .heap cell)
    (room : finalHeadroom ≤ headroom) (locals : Lean.FVarId → Option Value)
    (runs : ∀ after result,
      (CertiLean.Source.Model.prims.closeCallsAt globals P).call callee
        (values.map (Value.rename (compactAddress cell)))
        { (state.eraseObject cell).compactCell cell with locals } after result →
      CountedClightCallRun program runtime projectionIds function (GeneratedValueType · type)
        headroom finalHeadroom (values.map (Value.rename (compactAddress cell)))
        { (state.eraseObject cell).compactCell cell with locals } after result)
    {after : State} {result : Value}
    (step : (CertiLean.Source.Model.prims.closeCallsAt globals P).call callee values state
      after result) :
    CountedClightCallRun program runtime projectionIds function (GeneratedValueType · type)
      headroom finalHeadroom values state after result :=
  CountedClightCallRun.ofCompactCall globals P out other room
    (fun after result run =>
      (runs { after with locals } result
        (CertiLean.Source.Model.prims_closeCallsAt_ignoresLocals globals P run locals)).ofSameHeap
        rfl rfl rfl rfl)
    step

end CertiLeanTest.Heap.CellLocals

#print axioms CertiLean.Runtime.closedCall_ignoresLocals
#print axioms CertiLean.Source.Model.prim_ignoresLocals
#print axioms CertiLean.Source.Model.prims_closeCallsAt_ignoresLocals
#print axioms CertiLean.Source.Model.prims_closeCallsAt_compactCallAt
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.ofSameHeap
#print axioms CertiLean.CompCert.V318.Concrete.Runtime.CountedClightCallRun.ofCompactCall
#print axioms CertiLeanTest.Heap.CellLocals.usize_toNat_cleared
#print axioms CertiLeanTest.Heap.CellLocals.counted_call_any_locals
