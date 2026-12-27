/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Call

/-!
# Call runs from heaps below their allocation frontier

The world relation of every caller memory (`AllocationStateRelation`) gives the source state's
`HeapBelowNext` (`sourceWellFormed.heapBelowNext`). So a call run that is proved only for source
states whose heap lies below the allocation frontier holds for every source state:

* `AllocationStateRelation.forall_of_heapBelowNext`: every statement over all caller worlds,
  memories, argument values and frames from that world relation.
* Its instances `ClightCallRun.of_heapBelowNext`, `ClightCallRunAt.of_heapBelowNext` (at every
  predicate `good` of the worlds, states and memories) and `CountedClightCallRun.of_heapBelowNext`
  (at every headroom).

The refinement claims of the shaped routes state no `HeapBelowNext` premise; their proofs take it
from these theorems. Compiler IR → C refinement, for every program, runtime, function and call.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

/-- A statement over every set `reserved` of caller blocks, world `allocation`, memory `memory`,
list of argument values and caller frame, from `AllocationStateRelation` between `state` and
`memory`, that holds whenever the source heap of `state` lies below its allocation frontier holds:
the world relation gives the frontier. Every call run below is such a statement. -/
theorem AllocationStateRelation.forall_of_heapBelowNext {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {state : CertiLean.Runtime.State}
    {rest : (Block → Prop) → BlockAllocation → Memory.State → List Value → Clight.Function →
      ClightSemantics.LocalEnvironment (clightModel program runtime) →
      ClightSemantics.TempEnvironment (clightModel program runtime) →
      ClightSemantics.Continuation (clightModel program runtime) → Clight.Ident → Prop}
    (run : state.HeapBelowNext →
      ∀ reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary, AllocationStateRelation projectionIds reserved allocation state memory →
        rest reserved allocation memory argumentValues caller callerLocals callerTemps continuation
          temporary) :
    ∀ reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary, AllocationStateRelation projectionIds reserved allocation state memory →
      rest reserved allocation memory argumentValues caller callerLocals callerTemps continuation
        temporary :=
  fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation =>
    run relation.sourceWellFormed.heapBelowNext reserved allocation memory argumentValues caller
      callerLocals callerTemps continuation temporary relation

/-- A call run from `state` that holds whenever the source heap of `state` lies below its
allocation frontier holds: the world relation of every caller memory gives the frontier. -/
theorem ClightCallRun.of_heapBelowNext {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run : state.HeapBelowNext →
      ClightCallRun program runtime projectionIds function resultTyped arguments state
        finalState result) :
    ClightCallRun program runtime projectionIds function resultTyped arguments state finalState
      result :=
  AllocationStateRelation.forall_of_heapBelowNext run

/-- `ClightCallRun.of_heapBelowNext` at every predicate `good` of the worlds, states and
memories. -/
theorem ClightCallRunAt.of_heapBelowNext
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : CertiLean.Runtime.Value → Prop}
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (run : state.HeapBelowNext →
      ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
        finalState result) :
    ClightCallRunAt good program runtime projectionIds function resultTyped arguments state
      finalState result :=
  AllocationStateRelation.forall_of_heapBelowNext run

/-- `ClightCallRun.of_heapBelowNext` for the counted call runs. -/
theorem CountedClightCallRun.of_heapBelowNext {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : CertiLean.Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {arguments : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (run : state.HeapBelowNext →
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom arguments state finalState result) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result :=
  AllocationStateRelation.forall_of_heapBelowNext run

end CertiLean.CompCert.V318.Concrete.Runtime
