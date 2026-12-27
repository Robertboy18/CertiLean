/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.JoinedRunAt
public import CertiLean.Simulation.Concrete.Heap.Run
public import CertiLean.Simulation.Concrete.Jump.Returning

/-!
# The counted call of a callee whose body may declare join points

`CountedClightCallReturn.of_joinedRecursive`: let `callee` be a callee whose body may declare join
points (`JoinedCallee`), whose body has a counted simulation from `headroom` to `finalHeadroom` at
the fact `fact` (`CountedReturnRecursive`), with lexical entries anchored at the parameters and
body of the callee, at every Clight tail that is empty when the body emits no join point. Then the
Clight function of `callee` has the top-level counted call `CountedClightCallReturn` from the
arguments that bind its parameters: `CountedClightCallReturnAt.of_joinedRecursive` at the
premise that every caller world satisfies.

The root anchored at the callee is the one at which the jumps of a certified function have their
structural setup (`JoinedCallee.jumpStructural`), so the counted simulations that need it, such as
those of the blocks that declare join points inside `cases` arms or join bodies, give calls. A
generated function (`GeneratedCallee`) emits no join point at the top of its body, so for it the
simulation is needed only at the empty tail; the `example` below is that instance. The result
holds for every program, runtime, primitives and callee.

`CountedClightCallReturn.entries_of_joinedRecursive` is the same call from the arguments that the
generated function takes, the entries of the parameters that are not void (`nonvoidEntries`),
with lexical entries anchored at those parameters and the body, for every callee, void parameters
included. `CountedClightCallReturn.of_entries` turns such a call, at the premise that no parameter
is void, into one from all the arguments.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/--
**The top-level counted call of a callee whose body may declare join points (compiler IR → C refinement).**

Let `callee` be a callee whose body `callee.code` has a counted simulation called with `stop` from
`headroom` to `finalHeadroom` and the fact `fact` (`CountedReturnRecursive`) with lexical entries
anchored at the parameters and body of the callee, for every entry locals, root world, `reserved`
blocks, root memory and Clight tail that is empty when the body emits no join point
(`recursive`), of the source run to `.returned result bodyState`. When `bindParams` binds the
parameters of `callee.declaration` to `arguments` in the frame `Source.Model.enter state`, giving a
source state typed by the body's context that satisfies `fact`, and the body runs from it to
`result` in `bodyState`, the Clight function `callee.lowered.function` has a
`CountedClightCallReturn` from `headroom` to `finalHeadroom` from `arguments`, from `state` to
`Source.Model.leave state bodyState` with `result`, of the generated type
`callee.declaration.type`. It is `CountedClightCallReturnAt.of_joinedRecursive` at the premise
that every caller world satisfies, with the body simulation at every root memory and `reserved`
blocks.
-/
theorem CountedClightCallReturn.of_joinedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
          (clightTail : List Clight.Statement),
        (Direct.emitJoinPoints callee.directContext callee.code = .ok [] → clightTail = []) →
        CountedReturnRecursive program runtime primitives projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
          rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
          headroom finalHeadroom fact callee.code
          (some ⟨callee.declaration.params.toList, callee.code⟩) clightTail)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues relation counts valid related casted =>
    CountedClightCallReturnAt.of_joinedRecursive (premise := fun _ _ _ => True) callee
      (fun reserved _ memory _ entryLocals allocated rootAllocation _ clightTail joinFree =>
        recursive entryLocals allocated rootAllocation reserved memory clightTail joinFree)
      bound typed entryFact execution reserved allocation memory argumentValues relation counts
      valid trivial related casted

/--
A `CountedClightCallReturn` from the entries of `arguments` at the parameters `parameters` that are
not void (`nonvoidEntries`), when no parameter is void (`run`), is one from all of `arguments`,
when `parameters` has the length of `arguments` (`length`) and `function` has one parameter per
parameter that is not void (`filtered`): argument values related to all of `arguments` and cast
to the C parameters leave no parameter void (`ArgumentsRelation.filter_nonvoid`) and are related
to the entries that are not void (`ArgumentsRelation.nonvoid`).
-/
theorem CountedClightCallReturn.of_entries
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {function : Clight.Function}
    {resultTyped : Runtime.Value → Prop} {headroom finalHeadroom : Nat}
    {parameters : List (Param .impure)} {arguments : List Runtime.Value}
    {state finalState : Runtime.State} {result : Runtime.Value}
    (length : parameters.length = arguments.length)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run :
      (parameters.filter fun parameter => !parameter.type.isVoid) = parameters →
        CountedClightCallReturn program runtime projectionIds function resultTyped headroom
          finalHeadroom (nonvoidEntries parameters arguments) state finalState result) :
    CountedClightCallReturn program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result :=
  fun reserved allocation memory argumentValues relation counts valid related casted =>
    run (related.filter_nonvoid length filtered casted) reserved allocation memory argumentValues
      relation counts valid (related.nonvoid length filtered casted) casted

/--
**The top-level counted call of a callee whose body may declare join points, from the arguments
that are not void (compiler IR → C refinement).** Let `callee` be a callee whose body `callee.code` has a
counted simulation called with `stop` from `headroom` to `finalHeadroom` and the fact `fact`
(`CountedReturnRecursive`) with lexical entries anchored at the parameters of the callee that are
not void and its body, for every entry locals, root world, `reserved` blocks, root memory and
Clight tail that is empty when the body emits no join point (`recursive`), of the source run to
`.returned result bodyState`. When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `CountedClightCallReturn` from `headroom` to
`finalHeadroom` from the entries of `arguments` at the parameters that are not void
(`nonvoidEntries`), the arguments that the generated function takes, from `state` to
`Source.Model.leave state bodyState` with `result`, of the generated type
`callee.declaration.type`. It is `CountedClightCallReturnAt.entries_of_joinedRecursiveWith` at the
premise that every caller world satisfies and no further entry premise.
-/
theorem CountedClightCallReturn.entries_of_joinedRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : JoinedCallee program runtime)
    {primitives : Runtime.Primitives}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
          (clightTail : List Clight.Statement),
        (Direct.emitJoinPoints callee.directContext callee.code = .ok [] → clightTail = []) →
        CountedReturnRecursive program runtime primitives projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
          rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
          headroom finalHeadroom fact callee.code
          (some ⟨(callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
            callee.code⟩) clightTail)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  fun reserved allocation memory argumentValues relation counts valid related casted =>
    CountedClightCallReturnAt.entries_of_joinedRecursiveWith (premise := fun _ _ _ => True)
      (extras := []) callee
      (fun reserved _ memory _ entryLocals allocated rootAllocation _ clightTail joinFree =>
        recursive entryLocals allocated rootAllocation reserved memory clightTail joinFree)
      (fun _ _ _ _ _ _ _ _ _ _ member => nomatch member) bound typed entryFact execution reserved
      allocation memory argumentValues relation counts valid trivial related casted

/-- A generated function emits no join point at the top of its body (`GeneratedCallee.joinPoints`),
so `CountedClightCallReturn.of_joinedRecursive` needs its body simulation only at the empty Clight
tail, with lexical entries anchored at its parameters and body. An instance of the premise
`recursive`, from such a simulation at the empty tail. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (callee : GeneratedCallee program runtime) {primitives : Runtime.Primitives}
    {headroom finalHeadroom : Nat} {fact : Runtime.State → Prop}
    {arguments : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value}
    (recursive :
      ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
        (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
        CountedReturnRecursive program runtime primitives projectionIds
          callee.directContext callee.lowered .stop .stop entryLocals rootAllocation reserved
          rootMemory callee.declaration.type JoinEnv.empty (.returned result bodyState)
          headroom finalHeadroom fact callee.code
          (some ⟨callee.declaration.params.toList, callee.code⟩))
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution :
      Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallReturn.of_joinedRecursive callee.toJoinedCallee
    (fun entryLocals _ rootAllocation reserved rootMemory _ joinFree =>
      (joinFree callee.joinPoints) ▸ recursive entryLocals rootAllocation reserved rootMemory)
    bound typed entryFact execution

end CertiLean.CompCert.V318.Concrete.Runtime
