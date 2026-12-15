/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CallLet

/-!
# Counted calls without floors

A counted call is a `CountedClightCallRun` (`Heap/Call.lean`): from every memory related to the
caller's state with room for `headroom + cost` increments of every count (`CountsReady`), the call
returns to the caller's frame in a memory related to the final state with room for `headroom`.
The counts are those of the source heap, so no floor on them is assumed: no `CountsAtLeast`
(`Heap/AtLeast.lean`), no `ParametersAtLeast` and no `CallsDropWithin` (`Heap/CallFloor.lean`).

* `CallSignature program runtime`: the generated callee of a declaration and the headroom `cost`
  that one call uses;
* `CountedCallsOn … primitives headrooms signatures`: every call by `primitives.call` of a name
  with a signature, on arguments of the parameter types, keeps the caller's reads and is a
  `CountedClightCallRun` from `headroom + cost` to `headroom` at every headroom of the set
  `headrooms`;
* `CountedBodyOn … primitives headrooms signature`: every run of the body of the callee, entered
  with arguments of the parameter types, is a `CountedClightCallReturn` from `headroom + cost` to
  `headroom` at every headroom of `headrooms`; `CountedBodyOn.of_countedReturnRecursive` gives it
  from a counted simulation of the body at the fact `True` (`CountedReturnRecursive`,
  `Heap/Run.lean`);
* `CountedBodiesOn … P headrooms signatures`: every signature belongs to its declaration of `P`, no
  primitive answers its name, and its body is a `CountedBodyOn` whenever the calls are closed calls
  of `P` (`Source.closedCall`) and `CountedCallsOn`;
* `CountedBodiesOn.countedCallReturns`, `CountedBodiesOn.countedCalls`: the knot. The closed calls
  of `P` (`Source.closedCall`) of a name with a signature are `CountedClightCallReturn`s, so the
  closed calls are `CountedCallsOn`;
* `LocatedEntryRelation.countedSignatureLetRecursiveOn`: the counted call `let` of a callee with a
  signature, under `CountedCallsOn`: a counted simulation of the continuation at a headroom of
  `headrooms` extends to the `let` at `headroom + cost`.

`CountedCalls`, `CountedBody` and `CountedBodies` are the forms at every headroom
(`headrooms = fun _ => True`), with `CountedBody.of_countedReturnRecursive` and the `let`
`countedSignatureLetRecursive` as corollaries; the knot at every headroom is
`CountedBodiesOn.countedCallReturns` and `CountedBodiesOn.countedCalls` at that headroom set. The
headroom set `(· = 0)` with signatures of cost `0` is the knot of the counts without room
(`CountsReady 0`), where a full count saturates to `RefCount.stuck`.

All results are operational refinement statements (claim level (1)).
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- `CallSignature program runtime`: the generated callee `callee` of a declaration and the
headroom `cost` of the counts that one call of it uses. A definition of the interface, no claim
level. -/
structure CallSignature (program : CheckedProgram) (runtime : Runtime.Interface) : Type where
  /-- The generated callee. -/
  callee : GeneratedCallee program runtime
  /-- The headroom of the counts that one call uses. -/
  cost : Nat

/-- `HeadroomFits headroom`: a new object, whose count is 1, has room for increments by `headroom`
in total (`1 + headroom < 2 ^ 31`, `RefCount.IncrementFits`). A definition of the interface, no
claim level. -/
def HeadroomFits (headroom : Nat) : Prop :=
  (CertiLean.Runtime.RefCount.singleThreaded 1).IncrementFits headroom

/--
`CountedCallsOn program runtime projectionIds primitives headrooms signatures`: every call by
`primitives.call` of a name that `signatures` maps to `signature`, from `state` to `finalState`
with `result`, on arguments `values` of the parameter types of the callee (`ParametersTyped`),
keeps the caller's reads and is a `CountedClightCallRun` of `signature.callee.lowered.function`
from the entries of `values` at the parameters that are not void (`nonvoidEntries`), the arguments
that the C function takes, from `headroom + signature.cost` to `headroom`, whose result has the
generated type of the callee's result type, at every headroom of the set `headrooms` at which a
new object has room for
`headroom + signature.cost` increments (`HeadroomFits`). No floor is assumed on the counts of the
caller's heap. At `headrooms = (· = 0)` and signatures of cost `0` these are the calls that keep
the counts without room, `CountsReady 0`, a full count saturating to `RefCount.stuck`.
-/
def CountedCallsOn (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (headrooms : Nat → Prop)
    (signatures : Name → Option (CallSignature program runtime)) : Prop :=
  ∀ {name : Name} {signature : CallSignature program runtime}
    {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value},
    signatures name = some signature →
    ParametersTyped signature.callee.declaration.params.toList values →
    primitives.call name values state finalState result →
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      ∀ headroom, headrooms headroom → HeadroomFits (headroom + signature.cost) →
        CountedClightCallRun program runtime projectionIds signature.callee.lowered.function
          (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
          headroom (nonvoidEntries signature.callee.declaration.params.toList values) state
          finalState result

/--
`CountedCalls program runtime projectionIds primitives signatures`: `CountedCallsOn` at every
headroom: every call by `primitives.call` of a name with a signature, on arguments of the parameter
types, keeps the caller's reads and is a `CountedClightCallRun` from `headroom + signature.cost`
to `headroom` at every headroom with `HeadroomFits (headroom + signature.cost)`.
-/
abbrev CountedCalls (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signatures : Name → Option (CallSignature program runtime)) : Prop :=
  CountedCallsOn program runtime projectionIds primitives (fun _ => True) signatures

/--
`CountedBodyOn program runtime projectionIds primitives headrooms signature`: every run of the
body `signature.callee.code` over `primitives` to `result` in `bodyState`, entered from the frame
`Source.Model.enter state` with the parameters bound to arguments of their types, is a
`CountedClightCallReturn` of `signature.callee.lowered.function` from the entries of the arguments
at the parameters that are not void (`nonvoidEntries`) from `headroom + signature.cost` to
`headroom` from `state` to `Source.Model.leave state bodyState`, at every headroom of `headrooms`
with `HeadroomFits (headroom + signature.cost)`.
-/
def CountedBodyOn (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (headrooms : Nat → Prop) (signature : CallSignature program runtime) : Prop :=
  ∀ {values : List Runtime.Value} {state entryState bodyState : Runtime.State}
    {result : Runtime.Value},
    ParametersTyped signature.callee.declaration.params.toList values →
    bindParams (Runtime.model primitives) signature.callee.declaration.params.toList values
        (Source.Model.enter state) = some entryState →
    Exec (Runtime.model primitives) .empty entryState signature.callee.code
        (.returned result bodyState) →
    ∀ headroom, headrooms headroom → HeadroomFits (headroom + signature.cost) →
      CountedClightCallReturn program runtime projectionIds signature.callee.lowered.function
        (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
        headroom (nonvoidEntries signature.callee.declaration.params.toList values) state
        (Source.Model.leave state bodyState) result

/--
`CountedBody program runtime projectionIds primitives signature`: `CountedBodyOn` at every
headroom: every run of the body of the callee, entered with arguments of the parameter types, is a
`CountedClightCallReturn` from `headroom + signature.cost` to `headroom` at every headroom with
`HeadroomFits (headroom + signature.cost)`.
-/
abbrev CountedBody (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (signature : CallSignature program runtime) : Prop :=
  CountedBodyOn program runtime projectionIds primitives (fun _ => True) signature

/--
**A body with a counted simulation at the fact `True` is a counted body (claim level 1).**

When, for every result and final body state and every headroom of `headrooms` with
`HeadroomFits (headroom + signature.cost)`, the body `signature.callee.code`
has a counted simulation called with `stop` from `headroom + signature.cost` to `headroom` at the
fact `True` (`CountedReturnRecursive`), for every entry locals of the function entry, root world,
`reserved` blocks and root memory, the body is a `CountedBodyOn` at `headrooms`
(`CountedClightCallReturn.of_countedReturnRecursive`; the bound frame is typed by
`SourceStateTyped.of_bindParams`).
-/
theorem CountedBodyOn.of_countedReturnRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {headrooms : Nat → Prop} {signature : CallSignature program runtime}
    (recursive :
      ∀ (result : Runtime.Value) (bodyState : Runtime.State) (headroom : Nat),
        headrooms headroom → HeadroomFits (headroom + signature.cost) →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            signature.callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          CountedReturnRecursive program runtime primitives projectionIds
            signature.callee.directContext signature.callee.lowered .stop .stop entryLocals
            rootAllocation reserved rootMemory signature.callee.declaration.type JoinEnv.empty
            (.returned result bodyState) (headroom + signature.cost) headroom (fun _ => True)
            signature.callee.code) :
    CountedBodyOn program runtime projectionIds primitives headrooms signature := by
  intro values state entryState bodyState result typed bound execution headroom admitted fits
  exact CountedClightCallReturn.of_countedReturnRecursive signature.callee
    (recursive result bodyState headroom admitted fits) bound
    (SourceStateTyped.of_bindParams signature.callee.parameterTypes typed
      (SourceStateTyped.enter signature.callee.directContext state) bound)
    trivial execution

/--
**A body with a counted simulation at the fact `True` is a counted body (claim level 1).**

`CountedBodyOn.of_countedReturnRecursive` at every headroom: when, for every result and final body
state and every headroom with `HeadroomFits (headroom + signature.cost)`, the body
`signature.callee.code` has a counted simulation called with `stop` from
`headroom + signature.cost` to `headroom` at the fact `True` (`CountedReturnRecursive`), for every
entry locals of the function entry, root world, `reserved` blocks and root memory, the body is a
`CountedBody`.
-/
theorem CountedBody.of_countedReturnRecursive
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {signature : CallSignature program runtime}
    (recursive :
      ∀ (result : Runtime.Value) (bodyState : Runtime.State) (headroom : Nat),
        HeadroomFits (headroom + signature.cost) →
        ∀ (entryLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)),
        ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
            signature.callee.lowered.function entryLocals →
        ∀ (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State),
          CountedReturnRecursive program runtime primitives projectionIds
            signature.callee.directContext signature.callee.lowered .stop .stop entryLocals
            rootAllocation reserved rootMemory signature.callee.declaration.type JoinEnv.empty
            (.returned result bodyState) (headroom + signature.cost) headroom (fun _ => True)
            signature.callee.code) :
    CountedBody program runtime projectionIds primitives signature :=
  CountedBodyOn.of_countedReturnRecursive fun result bodyState headroom _ =>
    recursive result bodyState headroom

/--
`CountedBodiesOn program runtime projectionIds primitives P headrooms signatures`: the module `P`
over the primitives `primitives` has counted bodies at the headrooms `headrooms` for the
signatures `signatures`:

* every declaration of `P` with the name of a signature is the declaration of its callee
  (`declaration_eq`);
* no primitive call answers the name of a signature (`primitive`);
* for every call relation `R` whose calls are closed calls of `P` over `primitives.call`
  (`Source.closedCall`) and `CountedCallsOn … headrooms`, the body of every signature is a
  `CountedBodyOn … headrooms` over the primitives with the calls of `R` (`body`).

`body` may use that the calls of `R` are closed calls of `P`. Not done: a counted call `let` of an
extern or header callee in a body, which would take the call apart with `Source.closedCall_cases`
and needs a Clight run of the header function.
-/
structure CountedBodiesOn (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (headrooms : Nat → Prop)
    (signatures : Name → Option (CallSignature program runtime)) : Prop where
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- Under closed counted calls, every body is a counted body. -/
  body :
    ∀ R : Source.CallRel (Runtime.model primitives),
      (∀ name values state finalState result, R name values state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name values state finalState result) →
      CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
          signatures →
      ∀ name signature, signatures name = some signature →
        CountedBodyOn program runtime projectionIds { primitives with call := R } headrooms
          signature

/--
`CountedBodies program runtime projectionIds primitives P signatures`: `CountedBodiesOn` at every
headroom: every signature belongs to its declaration of `P`, no primitive answers its name, and
under every call relation of closed calls of `P` that are `CountedCalls`, the body of every
signature is a `CountedBody`.
-/
abbrev CountedBodies (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) (signatures : Name → Option (CallSignature program runtime)) :
    Prop :=
  CountedBodiesOn program runtime projectionIds primitives P (fun _ => True) signatures

/-- **The module without signatures has counted bodies (claim level 1).** Every module over every
primitive set is `CountedBodies` for the empty signature map. -/
theorem CountedBodies.empty (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (primitives : Runtime.Primitives)
    (P : List (Decl .impure)) :
    CountedBodies program runtime projectionIds primitives P (fun _ => none) where
  declaration_eq := fun _ _ signature_eq => nomatch signature_eq
  primitive := fun _ _ _ _ _ _ => rfl
  body := fun _ _ _ _ _ signature_eq => nomatch signature_eq

/--
**The knot of counted calls without floors (claim level 1).**

For a module `P` over `primitives` with counted bodies at the headrooms `headrooms` for
`signatures` (`CountedBodiesOn`), every closed call of `P` over `primitives.call`
(`Source.closedCall`) of a name that `signatures` maps to `signature`, on arguments of the
parameter types, keeps the caller's reads and is a `CountedClightCallReturn` of
`signature.callee.lowered.function` from the entries of the arguments at the parameters that are
not void (`nonvoidEntries`) from `headroom + signature.cost` to `headroom` at every
headroom of `headrooms` with `HeadroomFits (headroom + signature.cost)`. By
`Source.closedCall_induction`: the inner calls of a body are closed calls that satisfy the claim, so
they are closed calls and `CountedCallsOn … headrooms` (`CountedClightCallReturn.callRun`), and the
body is a `CountedBodyOn … headrooms` under them.
-/
theorem CountedBodiesOn.countedCallReturns
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)} {headrooms : Nat → Prop}
    {signatures : Name → Option (CallSignature program runtime)}
    (bodies : CountedBodiesOn program runtime projectionIds primitives P headrooms signatures)
    {name : Name} {signature : CallSignature program runtime}
    {values : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (signature_eq : signatures name = some signature)
    (typed : ParametersTyped signature.callee.declaration.params.toList values)
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
      ∀ headroom, headrooms headroom → HeadroomFits (headroom + signature.cost) →
        CountedClightCallReturn program runtime projectionIds signature.callee.lowered.function
          (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
          headroom (nonvoidEntries signature.callee.declaration.params.toList values) state
          finalState result := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      ∀ signature : CallSignature program runtime,
        signatures name = some signature →
          ParametersTyped signature.callee.declaration.params.toList values →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              ∀ headroom, headrooms headroom → HeadroomFits (headroom + signature.cost) →
                CountedClightCallReturn program runtime projectionIds
                  signature.callee.lowered.function
                  (GeneratedValueType · signature.callee.declaration.type)
                  (headroom + signature.cost) headroom
                  (nonvoidEntries signature.callee.declaration.params.toList values) state
                  finalState result)
    ?_ ?_ call signature signature_eq typed
  · intro name values state finalState result primitive signature signature_eq
    rw [bodies.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R closed inner d member body value values state entryState result bodyState binding
      execution signature signature_eq typed
    obtain rfl := bodies.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have calls :
        CountedCallsOn program runtime projectionIds { primitives with call := R } headrooms
          signatures :=
      fun signature_eq typed call =>
        let ⟨reads, returns⟩ := inner _ _ _ _ _ call _ signature_eq typed
        ⟨reads, fun headroom admitted fits => (returns headroom admitted fits).callRun⟩
    have bindingWithCall :
        bindParams (Runtime.model { primitives with call := R })
            signature.callee.declaration.params.toList values (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
    exact ⟨fun _ => rfl,
      bodies.body R closed calls _ signature signature_eq typed bindingWithCall execution⟩

/--
**The closed calls of a module with counted bodies are counted calls (claim level 1).**

`CountedBodiesOn.countedCallReturns` at every caller frame (`CountedClightCallReturn.callRun`):
the closed calls of `P` over `primitives.call` are `CountedCallsOn … headrooms` for `signatures`.
-/
theorem CountedBodiesOn.countedCalls
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {P : List (Decl .impure)} {headrooms : Nat → Prop}
    {signatures : Name → Option (CallSignature program runtime)}
    (bodies : CountedBodiesOn program runtime projectionIds primitives P headrooms signatures) :
    CountedCallsOn program runtime projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      headrooms signatures := fun signature_eq typed call =>
  let ⟨reads, returns⟩ := bodies.countedCallReturns signature_eq typed call
  ⟨reads, fun headroom admitted fits => (returns headroom admitted fits).callRun⟩

/-- A `CountedClightCallRun` of a Clight function with one C parameter per parameter of
`parameters` that is not void, from the entries of a list `arguments` of the parameter types at the
parameters that are not void (`nonvoidEntries`), is its `CountedClightCallRun` from `arguments`
(`BlockAllocation.ArgumentsRelation.nonvoid`; with a void parameter the conclusion holds
vacuously). -/
theorem CountedClightCallRun.allArguments {program : CheckedProgram}
    {runtime : Runtime.Interface} {projectionIds : ProjectionHeaderClight.Identifiers}
    {function : Clight.Function} {resultTyped : Runtime.Value → Prop}
    {headroom finalHeadroom : Nat} {parameters : List (Param .impure)}
    {arguments : List Runtime.Value} {state finalState : Runtime.State} {result : Runtime.Value}
    (typed : ParametersTyped parameters arguments)
    (filtered :
      (parameters.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length)
    (run :
      CountedClightCallRun program runtime projectionIds function resultTyped headroom
        finalHeadroom (nonvoidEntries parameters arguments) state finalState result) :
    CountedClightCallRun program runtime projectionIds function resultTyped headroom
      finalHeadroom arguments state finalState result := by
  have length : parameters.length = arguments.length := by
    clear run filtered
    induction typed <;> simp_all
  exact fun reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts valid related casted =>
    run reserved allocation memory argumentValues caller callerLocals callerTemps continuation
      temporary relation counts valid (related.nonvoid length filtered casted) casted

namespace LocatedEntryRelation

/--
**The counted call `let` of a callee with a signature (claim level 1).**

`countedCallLetRecursive` (`Heap/CallLet.lean`) for the `CallLet` `call` of a name that
`signatures` maps to `signature`, that is not a self tail call (`notTail`), with the generated
function of the signature (`function_eq`), arguments whose locals have the parameter types
(`parameterTypes`) and a result type that the `let` accepts (`resultTyped`), when the calls of
`primitives` are `CountedCallsOn … headrooms` and `headroom` is one of `headrooms`: a
counted simulation of the continuation `next` at headroom `headroom` and fact `nextFact` extends to
`let x := f arguments; next` at headroom `headroom + signature.cost` and fact `fact`, at every
result relation, when a new object has room for `headroom + signature.cost` increments
(`fits`). The fact is not a floor: `transport` only has to carry it through the source
evaluation of the `let`.
-/
theorem countedSignatureLetRecursiveOn
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functions : Name → Option Clight.Function}
    {signatures : Name → Option (CallSignature program runtime)}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {headrooms : Nat → Prop}
    (calls : CountedCallsOn program runtime projectionIds primitives headrooms signatures)
    (admitted : headrooms headroom)
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    {signature : CallSignature program runtime}
    (signature_eq : signatures call.name = some signature)
    (fits : HeadroomFits (headroom + signature.cost))
    (function_eq : call.function = signature.callee.lowered.function)
    (parameterTypes :
      CallParameterTypes directContext call.arguments.toList
        signature.callee.declaration.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ result, GeneratedValueType result signature.callee.declaration.type →
        GeneratedValueType result declaration.type)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + signature.cost) fact
      (.let declaration next) :=
  countedCallLetRecursive (above := fun _ _ _ => True) (fun _ _ => trivial) call notTail
    argumentsSetup
    (fun _ sourceTyped evaluation callStep => by
      have typed := CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation
      obtain ⟨reads, run⟩ := calls signature_eq typed callStep
      rw [function_eq]
      exact
        ⟨reads,
          (((run headroom admitted fits).allArguments typed
            signature.callee.parameters_length).mono (resultTyped _) (Nat.le_refl _)
            (Nat.le_refl _)).above⟩)
    (fun holds _ evaluation => transport holds evaluation) nextRecursive

/--
**The counted call `let` of a callee with a signature (claim level 1).**

`countedSignatureLetRecursiveOn` at every headroom: for the `CallLet` `call` of a name that
`signatures` maps to `signature`, not a self tail call, with the generated function of the
signature, arguments of the parameter types and a result type that the `let` accepts, when the
calls of `primitives` are `CountedCalls`, a counted simulation of the continuation `next` at
headroom `headroom` and fact `nextFact` extends to `let x := f arguments; next` at headroom
`headroom + signature.cost` and fact `fact`, at every result relation, when a new object has room
for `headroom + signature.cost` increments (`fits`).
-/
theorem countedSignatureLetRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {functions : Name → Option Clight.Function}
    {signatures : Name → Option (CallSignature program runtime)}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    (calls : CountedCalls program runtime projectionIds primitives signatures)
    (call : CallLet program directContext lowered.function functions declaration)
    (notTail : Direct.isTailCall directContext (.let declaration next) = false)
    {signature : CallSignature program runtime}
    (signature_eq : signatures call.name = some signature)
    (fits : HeadroomFits (headroom + signature.cost))
    (function_eq : call.function = signature.callee.lowered.function)
    (parameterTypes :
      CallParameterTypes directContext call.arguments.toList
        signature.callee.declaration.params.toList)
    (argumentsSetup :
      CallArgumentsSetups primitives program runtime projectionIds directContext targetLocals
        call.arguments.toList (call.function.parameters.map Prod.snd))
    (resultTyped :
      ∀ result, GeneratedValueType result signature.callee.declaration.type →
        GeneratedValueType result declaration.type)
    (transport :
      ∀ {sourceState evaluatedState : Runtime.State} {value : Runtime.Value},
        fact sourceState →
        EvalLet (Runtime.model primitives) sourceState declaration.type declaration.value
          evaluatedState value →
        nextFact (evaluatedState.write declaration.fvarId value))
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom nextFact next) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation (headroom + signature.cost) fact
      (.let declaration next) :=
  countedSignatureLetRecursiveOn (headrooms := fun _ => True) calls trivial call notTail
    signature_eq fits function_eq parameterTypes argumentsSetup resultTyped transport nextRecursive

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
