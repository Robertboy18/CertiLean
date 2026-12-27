/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Closing.Counted.Reached
public import CertiLean.EndToEnd.Closing.TableTyped

/-!
# The shaped counted claims at reached memories

The shaped counted claims (`CountedShapedCallRefines`, `CountedTypedCallRefines`,
`CountedTableTypedCallRefines` and their module forms) conclude a `CountedClightCallRun` at
headroom 0 from every source run whose arguments meet a premise on the source heap at the entry
(`ParametersShaped`, `ParametersRepresent` or `ParametersOfTypes`). The caller conditions of
that run, `AllocationStateRelation` and `CountsReady 0`, hold at every memory reached from the
initial memory of the program by emitted closure placements and constructor objects
(`ClosureEntryReached.ready`), so each of these claims gives the same run from every such memory,
with the premise on the arguments kept and no premise on the memory:

* `CountedReachedRuns.of_counted`: every family of counted runs at headroom 0 under a premise
  `pre` on the arguments and the source state at the entry gives `CountedReachedRuns` at that
  premise and the constant runtime map;
* `CountedShapedCallRefines.reachedRuns`, `CountedShapedModuleCallRefines.reachedRuns`,
  `CountedTypedCallRefines.reachedRuns`, `CountedTypedModuleCallRefines.reachedRuns`,
  `CountedTableTypedCallRefines.reachedRuns` and `CountedTableTypedModuleCallRefines.reachedRuns`:
  each shaped counted claim at its premise, one line each.

All of this holds for every program, runtime, projection identifiers, shape, type or table
context, function and body. Memories reached through other emitted code are not covered: from them
the shaped counted claim, under `CountsReady 0`, is the statement.
-/

@[expose] public section

namespace CertiLean.EndToEnd

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

/-- **Every counted run at headroom 0 under a premise on the arguments runs from every reached
memory.** A `CountedClightCallRun` at headroom 0 at every typed terminating source run whose
arguments and source state meet `pre` drops its final counts
(`ClightCallRunBetween.readyCallRun`) and runs from every reached memory
(`CountedReachedRun.of_countedRun`): `CountedReachedRuns` at `pre` and the constant runtime map.
For every program, runtime, projection identifiers, premise, function and body. -/
theorem CountedReachedRuns.of_counted {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {primitives : CertiLean.Runtime.Primitives}
    {pre : List CertiLean.Runtime.Value → CertiLean.Runtime.State → Prop}
    {entries : List CertiLean.Runtime.Value → List CertiLean.Runtime.Value}
    {function : Clight.Function} {declaration : Decl .impure} {code : Code .impure}
    (refines :
      ∀ (arguments : List CertiLean.Runtime.Value)
        (state entryState bodyState : CertiLean.Runtime.State)
        (result : CertiLean.Runtime.Value),
        ParametersTyped declaration.params.toList arguments →
        pre arguments state →
        bindParams (CertiLean.Runtime.model primitives) declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
        Exec (CertiLean.Runtime.model primitives) .empty entryState code
            (.returned result bodyState) →
        CountedClightCallRun program runtime projectionIds function
          (GeneratedValueType · declaration.type) 0 0 (entries arguments) state
          (Source.Model.leave state bodyState) result) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds primitives entries function
      declaration code pre :=
  fun arguments state entryState result bodyState typed holds bound execution =>
    CountedReachedRun.of_countedRun
      (refines arguments state entryState bodyState result typed holds bound
        execution).readyCallRun

end CertiLean.EndToEnd

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.EndToEnd
open CertiLean.EmitC
open CertiLean.Simulation.Concrete.Heap

variable {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : CertiLean.Runtime.Primitives}
  {P : List (Decl .impure)} {function : Clight.Function} {declaration : Decl .impure}
  {code : Code .impure}

/-- **The counted shaped claim at reached memories**, at the premise `ParametersShaped shapes`,
in the model of the closed calls of `[declaration]`, at the constant runtime map. -/
theorem CountedShapedCallRefines.reachedRuns {shapes : ShapeContext}
    (refines : CountedShapedCallRefines program runtime projectionIds primitives shapes function
      declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (primitives.closeCalls [declaration])
      id function declaration code
      (fun arguments state =>
        ParametersShaped shapes state.heap declaration.params.toList arguments) :=
  CountedReachedRuns.of_counted refines

/-- **The counted shaped module claim at reached memories**, at the premise
`ParametersShaped shapes`, in the model of the closed calls of `P`, from the arguments of the
parameters that are not void, at the constant runtime map. -/
theorem CountedShapedModuleCallRefines.reachedRuns {shapes : ShapeContext}
    (refines : CountedShapedModuleCallRefines program runtime projectionIds primitives shapes P
      function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds (primitives.closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code
      (fun arguments state =>
        ParametersShaped shapes state.heap declaration.params.toList arguments) :=
  CountedReachedRuns.of_counted refines

/-- **The counted typed claim at reached memories**, at the premise `ParametersRepresent types`,
in the model of the closed calls of `[declaration]`, at the constant runtime map. -/
theorem CountedTypedCallRefines.reachedRuns {types : TypeContext}
    (refines : CountedTypedCallRefines program runtime projectionIds primitives types function
      declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (primitives.closeCalls [declaration])
      id function declaration code
      (fun arguments state =>
        ParametersRepresent types state.heap declaration.params.toList arguments) :=
  CountedReachedRuns.of_counted refines

/-- **The counted typed module claim at reached memories**, at the premise
`ParametersRepresent types`, in the model of the closed calls of `P`, from the arguments of the
parameters that are not void, at the constant runtime map. -/
theorem CountedTypedModuleCallRefines.reachedRuns {types : TypeContext}
    (refines : CountedTypedModuleCallRefines program runtime projectionIds primitives types P
      function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds (primitives.closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code
      (fun arguments state =>
        ParametersRepresent types state.heap declaration.params.toList arguments) :=
  CountedReachedRuns.of_counted refines

/-- **The counted table-typed claim at reached memories**, at the premise
`ParametersOfTypes table types`, in the model of the closed calls of `[declaration]`, at the
constant runtime map. -/
theorem CountedTableTypedCallRefines.reachedRuns {table : TypeTable} {types : TableContext}
    (refines : CountedTableTypedCallRefines program runtime projectionIds primitives table types
      function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds
      (primitives.closeCalls [declaration])
      id function declaration code
      (fun arguments state =>
        ParametersOfTypes table types state.heap declaration.params.toList arguments) :=
  CountedReachedRuns.of_counted refines

/-- **The counted table-typed module claim at reached memories**, at the premise
`ParametersOfTypes table types`, in the model of the closed calls of `P`, from the arguments of
the parameters that are not void, at the constant runtime map. -/
theorem CountedTableTypedModuleCallRefines.reachedRuns {table : TypeTable} {types : TableContext}
    (refines : CountedTableTypedModuleCallRefines program runtime projectionIds primitives table
      types P function declaration code) :
    CountedReachedRuns program (fun _ _ => runtime) projectionIds (primitives.closeCalls P)
      (nonvoidEntries declaration.params.toList) function declaration code
      (fun arguments state =>
        ParametersOfTypes table types state.heap declaration.params.toList arguments) :=
  CountedReachedRuns.of_counted refines

end CertiLean.CompCert.V318.Concrete.Runtime
