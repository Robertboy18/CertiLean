/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.ScalarRecursive
import LeanCodegen.Simulation.Concrete.Root

/-!
# Generated bodies from a recursive simulation of the root code

`LocatedRoot.body_of_located` attaches a recursive
generated-body simulation of a function's root code, for any result relation,
to the emitted function body, for a body that emits no join points: the
simulation is taken as a function of the located entry of the root at the
lowering's initial state.  A closed example can therefore build the
simulation of its body by composing step lemmas by hand and obtain the exact
body certificate from this theorem, without a readiness certificate for the
whole body.

It holds with lexical entries anchored at any root and is an instance of
`body_of_locatedJoins`, the assembly of a simulation of `code` followed by
the lowered join points of the body, which is the statement for a body with
join points. A recursive simulation predicate gives its simulation by
application at the located entry: a `LocatedRecursive` simulation to the
typed source state, a root extension and the source execution, for the
result relation `ResultRelation`; a `ScalarLocatedRecursive` simulation also
to the scalar heap relation of the entry memory, for `ScalarResultRelation`.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen
open LeanCodegen.EmitC
open LeanCodegen.EmitC.RuntimeRefinement
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

namespace LocatedRoot

/--
For an emitted function with body `code`, entered at its exact located root
with lexical entries anchored at `lexicalRoot`, a recursive simulation of
`code` followed by the lowered join points of the body, under the function's
own continuation from the located entry of the root at the lowering's initial
state, for the result relation `resultRelation` pinned to `sourceResult`,
gives an exact generated-body certificate of `code` for `resultRelation` and
that same `sourceResult`.
-/
theorem body_of_locatedJoins
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    {lexicalRoot : Option LexicalRoot}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted lexicalRoot)
    (simulate :
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable continuation
          root.singleton.lowering.basicInitialState entryLocals entryTemps
          allocation outerMemory sourceJoins sourceState code
          root.singleton.lowering.clightJoins lexicalRoot →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult)
            directContext LP64ClightContext.context
            root.singleton.lowering.basicInitialState
            (Clight1FunctionEntry program runtime) lowered.function
            continuation entryLocals entryTemps outerMemory sourceJoins
            sourceState code sourceResult
            root.singleton.lowering.clightJoins)) :
    Nonempty
      (BodyCertificate resultRelation directContext
        LP64ClightContext.context (Clight1FunctionEntry program runtime)
        lowered continuation entryLocals entryTemps outerMemory sourceJoins
        sourceState code sourceResult emitted) :=
  let ⟨simulation⟩ := simulate root.located
  ⟨(root.singleton.lowering.assembly simulation emitted
    rfl).toBodyCertificate⟩

/--
For an emitted function whose body `code` emits no join points, entered at
its exact located root with lexical entries anchored at `lexicalRoot`, a
recursive simulation of `code` under the function's own continuation from the
located entry of the root at the lowering's initial state, for the result
relation `resultRelation` pinned to `sourceResult`, gives an exact
generated-body certificate of `code` for `resultRelation` and that same
`sourceResult`.
-/
theorem body_of_located
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {continuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {outerMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {code : Code .impure}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {emitted :
      EmittedFunctionStartPlacement directContext code
        LP64ClightContext.context lowered continuation}
    {lexicalRoot : Option LexicalRoot}
    (root :
      LocatedRoot program runtime projectionIds directContext
        lowered continuation entryLocals entryTemps allocation outerMemory
        sourceJoins sourceState code emitted lexicalRoot)
    (joinPoints : Direct.emitJoinPoints directContext code = .ok [])
    (simulate :
      LocatedEntryRelation program runtime projectionIds
          directContext lowered.function lowered.stringTable continuation
          root.singleton.lowering.basicInitialState entryLocals entryTemps
          allocation outerMemory sourceJoins sourceState code [] lexicalRoot →
        Nonempty
          (RecursiveSimulation.RecursiveBasicBlockSimulation
            (PinnedResultRelation resultRelation sourceResult)
            directContext LP64ClightContext.context
            root.singleton.lowering.basicInitialState
            (Clight1FunctionEntry program runtime) lowered.function
            continuation entryLocals entryTemps outerMemory sourceJoins
            sourceState code sourceResult [])) :
    Nonempty
      (BodyCertificate resultRelation directContext
        LP64ClightContext.context (Clight1FunctionEntry program runtime)
        lowered continuation entryLocals entryTemps outerMemory sourceJoins
        sourceState code sourceResult emitted) := by
  have joins_eq : root.singleton.lowering.clightJoins = [] :=
    root.singleton.lowering.clightJoins_eq_nil joinPoints
  refine root.body_of_locatedJoins fun located => ?_
  rw [joins_eq] at located ⊢
  exact simulate located

end LocatedRoot

end LeanCodegen.CompCert.V318.Concrete.Runtime
