/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.Return

/-!
# Counted runs whose `inc` and `dec` run at every count, on owned locals covered by their counts

The counted body recursion on the fact `CoveredFact frame owned`: `OwnedLocalsCovered frame owned`
(`Heap/CoveredLocals.lean`) with the heap scope `Source.Ownership.Invariant.ChildrenPresent` and
`State.CascadeHeap`. Unlike `CountsAtLeast floor` (`CountedCallRunReady`), it fixes no count of a
local, so a nonpersistent `dec` of an owned local runs at every count, the final one included,
and unlike `OwnedLocalsReady` (`LocalsRunReady`) it is kept across calls.

* `CallContract signature objects call`, `OwnedLocalsCovered.call_frame` and
  `OwnedLocalsCovered.returned` (`Heap/CallContract.lean`): the ownership contract of a call in
  the heap scope, the frame of a call under it, and `Entry` at the `return` of an owned local.
* `OwnedLocalsCovered.writeOwned` and `writeOwnedShared` (`Heap/CoveredShare.lean`): a new local
  whose value is not a heap reference is an owned local, any number of times, since it owns no
  address.
* `LocatedEntryRelation.coveredDecCallRecursive`, `.coveredDecKnownCallRecursive`,
  `.coveredIncRecursive`, `.coveredProjectionLetRecursive` and `.coveredCallLetRecursive`: the
  node rules of `countedDecCallRecursive`, `countedDecKnownCallRecursiveWith` (at `True`),
  `countedIncRecursive`, `countedProjectionLetRecursive` and `countedCallLetRecursive` at
  `CoveredFact`, whose inputs are the steps of `Heap/CoveredLocals.lean`,
  `OwnedLocalsCovered.decrementKnown` and `OwnedLocalsCovered.call_frame`.
* `CoveredFact`, its keep lemmas and `coveredArguments` (`Heap/CoveredFact.lean`): the covered
  fact, the stores and the `dec` that keep it, and the argument premise of the call rule for
  variable arguments that are owned locals or locals whose heap values are allocated.
* `scalarLiteralLet_unheaped`, `unboxLet_unheaped`, `naturalLet_unheaped`: the `let` of an
  unboxed scalar literal, an unbox at every type and the `let` of a `Nat` literal below
  `UInt32.size` keep the state and give a value that is not a heap reference.
* `CoveredCallRuns program runtime projectionIds primitives signatures`: the calls of the counted
  declarations `signatures` at `CoveredFact`: runs that keep the caller's reads and are counted
  Clight runs of their generated functions (`run`), and that keep `CallContract` at the borrow
  flags of their parameters and their costs (`contract`).
* `ObjectLocalsBoxed context owned state`: no owned local of an object type in `context` holds
  an unboxed scalar; it holds at a callee's entry (`ObjectLocalsBoxed.bindParams`) and is kept by
  every node of `CoveredRunReady`, so a constructor of owned object locals gets no scalar field
  (`CoveredFact.constructorLet`).
* `CoveredRunReady`: the bodies of `return` of an owned local, projection, nonpersistent and
  persistent `inc` and `dec`, call, scalar literal, `UInt8`, `UInt16` and `UInt32` unbox,
  `uint8_t` `cases` nodes (on the C `if` and the switch routes), `Nat` literals below
  `UInt32.size` and constructors of owned object locals with the stores into the new object that
  follow them (`LocatedEntryRelation.countedConstructorLetStripRecursive`, and
  `ScalarSetChain.exec_tail` for their runs), whose soundness
  `CoveredRunReady.countedReturnRecursive` is a counted simulation at `CoveredFact` when the calls
  are `CoveredCallRuns`.
* `LocatedEntryRelation.coveredCallLetRecursiveAbove`, `CoveredCallRunsAbove above`,
  `CoveredCallRuns.above` and `CoveredRunReady.countedReturnRecursiveAbove`: the call rule and the
  soundness of `CoveredRunReady` when the callees run only from caller worlds of a premise `above`
  (`CountedClightCallRunAbove`), which holds at every world and memory reached from the root;
  `coveredCallLetRecursive` and `CoveredRunReady.countedReturnRecursive` are their instances at the
  premise that always holds.
* `CoveredRunReady.returnsAt`: the source half of a covered call, for all programs, at every
  payload kind `kind` of every constructor payload that the release cascade frees: a run of a
  `CoveredRunReady` body from `OwnedLocalsCovered`, `ChildrenPresent`, `State.KindHeap kind`,
  `ObjectLocalsBoxed` and room for its headroom, under `CallContractWith` at `State.KindHeap kind`,
  returns at `Entry` for the result and the frame, with `ChildrenPresent` and
  `State.KindHeap kind`, with room for its final headroom, and with no unboxed scalar result at
  an object result type (`CoveredFact.decrement_kindHeap` and `CoveredFact.constructorLet_kindHeap`
  are its `dec` and constructor steps). `CoveredRunReady.returns` is its case of constructor
  payloads; `CoveredModule.callContractWith` is the source half of the closed calls of a module
  from it.
* `lower_coveredCallClightCallReturn`, `lower_coveredCallClightCallRun`: a `CoveredRunReady`
  body of a generated callee, entered at `CoveredFact`, is a counted Clight call of the callee:
  the target half of `CoveredCallRuns.run` for the calls of a module.
* `CoveredRunReady.withCall`: `CoveredRunReady` at another call relation.
* `CoveredFact.bindParams_kindHeap`, `CoveredFact.bindParams`: the covered fact at the callee's
  entry, for its owned parameters, from `Entry` for the owned arguments and a frame, with
  `ChildrenPresent` and `State.KindHeap kind` at every payload kind, and its case in the heap
  scope (`filterMap_ownedArguments`).
* `CountsFit.release`, `CountsFit.decrement`: a synchronous release and a nonpersistent `dec`
  with no known object count keep `CountsFit`, the room of `State.CascadeHeap.increment`.
* `CoveredCall projectionIds signature values state finalState result`: the outcome of one call
  of a counted declaration: it keeps the reads, and from `Entry` for the owned arguments and a
  frame, in the heap scope, with the arguments allocated, it is a top-level counted Clight call
  of the generated function (`CountedClightCallReturn`) and returns at `Entry` for the result and
  the frame, in the heap scope, with room for `headroom` from room for `headroom + cost`.
* `CoveredCallRuns.of_calls`: a call relation whose calls of the signatures have the outcome
  `CoveredCall` is `CoveredCallRuns`.
* `CoveredModule projectionIds primitives P signatures`: the module `P` whose declarations of
  the signatures are their callees, with distinct parameter names, no primitive call of their
  names, and bodies `CoveredRunReady` at their owned parameters for every frame and room.
* `callContractBoundWith_closedCall`, for all programs: the closed calls of a module whose bodies
  return from room for `headroom + cost`, at every `cost` that the cost relation `bounds` of the
  callee's signature gives the arguments and the caller's state, keep `CallContractBoundWith` at
  those relations (`signatureFlagsBounds`); `callContractWith_closedCall` is its case of the
  constant costs of the signatures.
* `CoveredModule.callContractWith`, for all programs: the closed calls of a covered module
  (`Source.closedCall`) keep `CallContractWith` at `State.KindHeap kind`, at every payload kind
  `kind` of every constructor payload that the release cascade frees. By
  `Source.closedCall_induction`: the callee's body runs from `CoveredFact.bindParams_kindHeap` at
  its entry and returns by `CoveredRunReady.returnsAt`, and leaving the callee's frame keeps the
  heap.
* `CoveredModule.coveredCalls` and `CoveredModule.coveredCallRuns`, for all programs: the closed
  calls of a covered module (`Source.closedCall`) have the outcome `CoveredCall`, so they are
  `CoveredCallRuns`. By `Source.closedCall_induction`: the callee's body runs from
  `CoveredFact.bindParams` at its entry, its target half is `lower_coveredCallClightCallReturn` and
  its source half `CoveredModule.callContractWith` at constructor payloads.

The instances in the tests are the module with no signature, the module `EndToEnd.FieldOf` at
the signature of `field`, whose body makes no call (the argument of the call in `fieldOf` is a
borrowed parameter), the module `EndToEnd.ToneOf` at the signature of `tone`, a `cases` on a
`uint8_t` parameter with literal alternatives, whose caller `toneOf` is covered by the `call`
constructor, and the module of `field` and `fieldOfOwned`, whose body releases its owned argument
with a `dec` after the call (`Heap.OwnedCallCovered`; certify proves such modules by the covered
route, `Tactic.Certify.CoveredRoute`). A body with another node (a box, a `cases` on an object, a
join point, a constructor with a borrowed or scalar argument) or with
a call argument that is not an owned local of the caller is not `CoveredRunReady`. The release of
objects other than constructors and of thread-shared counts, which `State.CascadeHeap` excludes, is
not covered. `return` of a borrowed local is not covered: the caller would receive a reference that
no count covers.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/-- The outcome of a covered call of the generated function of `signature` on `values` from
`state`, returning `result` in `finalState`: the call keeps the caller's reads, and from a state at
`Entry` (at the state itself) for the owned arguments and a frame `frame`, in the heap scope, with
every argument allocated:

* when the arguments have the parameter types, it is a `CountedClightCallReturn` of the generated
  function from `headroom + signature.cost` to `headroom`, at every headroom with
  `1 + (headroom + signature.cost) < 2 ^ 31`: the top-level call,
  which returns to every caller frame (`CountedClightCallReturn.callRun`) and at every call
  continuation (`CountedClightCallReturn.returning`);
* from room for `headroom + signature.cost` (`CountsFit`) below the largest count, with no
  unboxed scalar argument at a parameter of object type (`ObjectArgumentsBoxed`), it returns at
  `Entry` for the result and `frame` (at `finalState` itself), in the heap scope, with room for
  `headroom`, and the result is no unboxed scalar when the callee's result type is an object
  type. -/
def CoveredCall (projectionIds : ProjectionHeaderClight.Identifiers)
    (signature : CountedSignature certified program runtime)
    (values : List CertiLean.Runtime.Value) (state finalState : CertiLean.Runtime.State)
    (result : CertiLean.Runtime.Value) : Prop :=
  (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
    ∀ frame : List CertiLean.Runtime.Value,
      CertiLean.Source.Ownership.Invariant.Entry
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) values ++ frame)
          state state →
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap →
      (∀ address, CertiLean.Runtime.Value.heap address ∈ values →
        (state.heap address).isSome) →
      (ParametersTyped signature.callee.declaration.params.toList values →
        ∀ headroom, 1 + (headroom + signature.cost) < 2 ^ 31 →
          CountedClightCallReturn program runtime projectionIds signature.callee.lowered.function
            (GeneratedValueType · signature.callee.declaration.type) (headroom + signature.cost)
            headroom values state finalState result) ∧
      ∀ headroom, CountsFit (headroom + signature.cost) state →
        CertiLean.Runtime.ObjectArgumentsBoxed
          (signature.callee.declaration.params.toList.map fun parameter =>
            Direct.isObjectType parameter.type) values →
        1 + (headroom + signature.cost) < 2 ^ 31 →
        CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
          CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
          finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
          (Direct.isObjectType signature.callee.declaration.type = true →
            ∀ scalar, result ≠ .scalar scalar)

/-- The calls by `primitives.call` of the names of `signatures` are `CoveredCallRuns` when every
call of a name that `signatures` maps to `signature` has the outcome `CoveredCall` of
`signature`. -/
theorem CoveredCallRuns.of_calls
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (calls :
      ∀ {name : Name} {signature : CountedSignature certified program runtime}
        {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
        {result : CertiLean.Runtime.Value},
        signatures name = some signature →
        primitives.call name values state finalState result →
        CoveredCall projectionIds signature values state finalState result) :
    CoveredCallRuns program runtime projectionIds primitives signatures where
  run := fun signature_eq typed entry scope allocated call =>
    let ⟨reads, covered⟩ := calls signature_eq call
    ⟨reads, fun headroom bounded =>
      ((covered _ entry scope allocated).1 typed headroom bounded).callRun⟩
  contract := by
    intro callee flags cost arguments state state' result frame headroom flags_eq call entry
      scope fits allocated boxedArguments bounded
    simp only [signatureFlagsCosts, Option.map_eq_some_iff, Prod.mk.injEq] at flags_eq
    obtain ⟨signature, signature_eq, flags_eq, cost_eq⟩ := flags_eq
    subst flags_eq cost_eq
    rw [signatureObjects_of_eq signature_eq] at boxedArguments ⊢
    obtain ⟨reads, covered⟩ := calls signature_eq call
    exact ⟨reads, (covered frame entry scope allocated).2 headroom fits boxedArguments bounded⟩

/-- A module `P` over `primitives` whose bodies are covered at the signatures `signatures`: the
premise `CountedModule` with `CoveredRunReady` at the owned parameters, from
`headroom + signature.cost` to `headroom`, for every caller frame, in place of
`CountedCallRunReady`, and with distinct parameter names, which the covered fact at the callee's
entry reads back (`CoveredFact.bindParams`). -/
structure CoveredModule (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives) (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- The program is the one of the certificate. -/
  input_eq : program.input = certified.program
  /-- Every declaration of `P` with the name of a signature is its callee's declaration. -/
  declaration_eq :
    ∀ name signature, signatures name = some signature →
      ∀ d ∈ P, d.name = name → d = signature.callee.declaration
  /-- No primitive call answers the name of a signature. -/
  primitive :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → signatures name = none
  /-- The parameters of every callee have distinct names. -/
  distinct :
    ∀ name signature, signatures name = some signature →
      (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup
  /-- Every body is covered at its owned parameters, for every caller frame, with calls of the
  signatures. -/
  ready :
    ∀ name signature, signatures name = some signature → ∀ frame headroom,
      CoveredRunReady certified program runtime projectionIds primitives
        signature.callee.directContext signature.callee.declaration.type
        signature.callee.lowered.function signatures frame headroom (headroom + signature.cost)
        (CertiLean.Runtime.ownedArguments
          (signature.callee.declaration.params.toList.map (·.borrow))
          (signature.callee.declaration.params.toList.map (·.fvarId)))
        signature.callee.code

/--
**The closed calls of a module whose bodies return under the contract keep the call contract at
cost relations, for all programs.** For a module `P` over `primitives` with signatures
`signatures` whose declarations with a signature's name are its callee's declaration
(`declaration_eq`), whose primitive calls have no signature (`primitive`), whose callees have
distinct parameter names (`distinct`), and whose bodies return (`returns`): for every call
relation `R` within the closed calls of `P` that keeps `CallContractBoundWith` at
`State.KindHeap kind` and the cost relations `bounds`, every run under `R` of a callee's body,
entered by binding the arguments `values` from a caller's state `callerState` with
`bounds signature values callerState cost`, from the covered fact of its owned parameters, in the
heap scope, from room for `headroom + cost`, ends at `Entry` for the result and the frame, with
`ChildrenPresent` and `State.KindHeap kind`, with room for `headroom` and no unboxed scalar result
of object type. Then the closed calls of `P` over `primitives.call` keep `CallContractBoundWith`
at `State.KindHeap kind`, at the borrow flags of the signatures and the relations `bounds`.

By `Source.closedCall_induction`, at the contract of each call: a primitive call has no signature;
a call of a declaration of `P` runs the callee's body from its entry
(`CoveredFact.bindParams_kindHeap`, `distinct`), with the calls of the body under the contract by
the induction hypothesis, so `returns` gives the return, from no unboxed scalar in an owned
parameter of object type (`ObjectLocalsBoxed.bindParams`); leaving the callee restores the
caller's locals and keeps the callee's heap and next address.
-/
theorem callContractBoundWith_closedCall
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {bounds : CountedSignature certified program runtime → List CertiLean.Runtime.Value →
      CertiLean.Runtime.State → Nat → Prop}
    {kind : CertiLean.Runtime.Payload → Prop}
    (declaration_eq :
      ∀ name signature, signatures name = some signature →
        ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → signatures name = none)
    (distinct :
      ∀ name signature, signatures name = some signature →
        (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (returns :
      ∀ name signature, signatures name = some signature →
        ∀ R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
            CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop,
          (∀ name values state finalState result, R name values state finalState result →
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name values state finalState result) →
          CertiLean.Runtime.CallContractBoundWith (CertiLean.Runtime.State.KindHeap kind)
            (signatureFlagsBounds signatures bounds) (signatureObjects signatures) R →
          ∀ frame headroom cost values callerState state finalState result,
            bounds signature values callerState cost →
            bindParams (Runtime.model { primitives with call := R })
                signature.callee.declaration.params.toList values
                (Source.Model.enter callerState) = some state →
            let owned := CertiLean.Runtime.ownedArguments
              (signature.callee.declaration.params.toList.map (·.borrow))
              (signature.callee.declaration.params.toList.map (·.fvarId))
            CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
                CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧
                state.KindHeap kind →
              ObjectLocalsBoxed signature.callee.directContext owned state →
              CountsFit (headroom + cost) state →
              1 + (headroom + cost) < 2 ^ 31 →
              Exec (Runtime.model { primitives with call := R }) .empty state
                signature.callee.code (.returned result finalState) →
              CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState
                  finalState ∧
                CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
                finalState.KindHeap kind ∧ CountsFit headroom finalState ∧
                (Direct.isObjectType signature.callee.declaration.type = true →
                  ∀ scalar, result ≠ .scalar scalar)) :
    CertiLean.Runtime.CallContractBoundWith (CertiLean.Runtime.State.KindHeap kind)
      (signatureFlagsBounds signatures bounds) (signatureObjects signatures)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) := by
  intro name flags bound cost values state finalState result frame headroom flags_eq call
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      CertiLean.Runtime.CallContractBoundWith (CertiLean.Runtime.State.KindHeap kind)
        (signatureFlagsBounds signatures bounds) (signatureObjects signatures)
        fun name' values' state' finalState' result' => name = name' ∧ values = values' ∧
          state = state' ∧ finalState = finalState' ∧ result = result')
    ?_ ?_ call name flags bound cost values state finalState result frame headroom flags_eq
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro name values state finalState result called _ _ _ _ _ _ _ _ _ _ flags_eq same
    obtain ⟨rfl, -, -, -, -⟩ := same
    simp [signatureFlagsBounds, primitive _ _ _ _ _ called] at flags_eq
  · intro R sub inner d member body value values state entryState result bodyState binding
      execution _ flags bound cost _ _ _ _ frame headroom flags_eq same bounded entry scope fits
      allocated boxedArguments room
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := same
    simp only [signatureFlagsBounds, Option.map_eq_some_iff, Prod.mk.injEq] at flags_eq
    obtain ⟨signature, signature_eq, rfl, rfl⟩ := flags_eq
    obtain rfl := declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have contract :
        CertiLean.Runtime.CallContractBoundWith (CertiLean.Runtime.State.KindHeap kind)
          (signatureFlagsBounds signatures bounds) (signatureObjects signatures) R :=
      fun name flags bound cost values state finalState result frame headroom flags_eq call =>
        inner _ _ _ _ _ call name flags bound cost values state finalState result frame headroom
          flags_eq ⟨rfl, rfl, rfl, rfl, rfl⟩
    have bindingWithCall :
        bindParams (Runtime.model { primitives with call := R })
            signature.callee.declaration.params.toList values (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
    have heap_eq : entryState.heap = state.heap :=
      (CertiLean.Runtime.State.heap_next_of_bindParams binding).1
    rw [signatureObjects_of_eq signature_eq] at boxedArguments ⊢
    obtain ⟨returned, children, heap, fits', boxedResult⟩ :=
      returns _ signature signature_eq R sub contract frame headroom cost values state _ _ _
        bounded bindingWithCall
        (CoveredFact.bindParams_kindHeap (distinct _ _ signature_eq) bindingWithCall entry
          scope)
        (ObjectLocalsBoxed.bindParams (distinct _ _ signature_eq)
          signature.callee.parameterTypes
          (fun _ member => (CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
          boxedArguments bindingWithCall)
        (fits.of_heap_eq heap_eq) room execution
    exact ⟨fun _ => rfl, ⟨CertiLean.Source.Ownership.Invariant.Rel.refl _, returned.below,
      returned.covers, returned.live⟩, children, heap, fits', boxedResult⟩

/-- `signatureFlagsCosts` is `signatureFlagsBounds` at the constant cost of each signature. -/
theorem signatureFlagsBounds_cost
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {name : Name} {flags : List Bool} {cost : Nat}
    (flags_eq : signatureFlagsCosts signatures name = some (flags, cost)) :
    signatureFlagsBounds signatures (fun signature _ _ n => n = signature.cost) name =
      some (flags, fun _ _ n => n = cost) := by
  simp only [signatureFlagsCosts, Option.map_eq_some_iff, Prod.mk.injEq] at flags_eq
  obtain ⟨signature, signature_eq, rfl, rfl⟩ := flags_eq
  simp only [signatureFlagsBounds, signature_eq, Option.map_some]

/-- **The closed calls of a module whose bodies return under the contract keep the call contract,
for all programs:** `callContractBoundWith_closedCall` at the constant cost of each signature
(`signatureFlagsBounds_cost`, `CallContractBoundWith.callContractWith`), at `CallContractWith` at
`State.KindHeap kind`, at the borrow flags and costs of the signatures, from bodies that return
from room for `headroom + signature.cost` with room for `headroom`. -/
theorem callContractWith_closedCall
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {kind : CertiLean.Runtime.Payload → Prop}
    (declaration_eq :
      ∀ name signature, signatures name = some signature →
        ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → signatures name = none)
    (distinct :
      ∀ name signature, signatures name = some signature →
        (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (returns :
      ∀ name signature, signatures name = some signature →
        ∀ R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
            CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop,
          (∀ name values state finalState result, R name values state finalState result →
            Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave name values state finalState result) →
          CertiLean.Runtime.CallContractWith (CertiLean.Runtime.State.KindHeap kind)
            (signatureFlagsCosts signatures) (signatureObjects signatures) R →
          ∀ frame headroom state finalState result,
            let owned := CertiLean.Runtime.ownedArguments
              (signature.callee.declaration.params.toList.map (·.borrow))
              (signature.callee.declaration.params.toList.map (·.fvarId))
            CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
                CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧
                state.KindHeap kind →
              ObjectLocalsBoxed signature.callee.directContext owned state →
              CountsFit (headroom + signature.cost) state →
              1 + (headroom + signature.cost) < 2 ^ 31 →
              Exec (Runtime.model { primitives with call := R }) .empty state
                signature.callee.code (.returned result finalState) →
              CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState
                  finalState ∧
                CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
                finalState.KindHeap kind ∧ CountsFit headroom finalState ∧
                (Direct.isObjectType signature.callee.declaration.type = true →
                  ∀ scalar, result ≠ .scalar scalar)) :
    CertiLean.Runtime.CallContractWith (CertiLean.Runtime.State.KindHeap kind)
      (signatureFlagsCosts signatures) (signatureObjects signatures)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  CertiLean.Runtime.CallContractBoundWith.callContractWith
    (fun _ _ _ => signatureFlagsBounds_cost)
    (callContractBoundWith_closedCall declaration_eq primitive distinct
      fun name signature signature_eq R sub contract frame headroom _ _ _ _ _ _ cost_eq _ =>
        cost_eq ▸ returns name signature signature_eq R sub
          (contract.callContractWith fun _ _ _ => signatureFlagsBounds_cost) frame headroom _ _ _)

/--
**The closed calls of a covered module keep the call contract at every heap kind, for all
programs.** For a covered module `P` over `primitives` with signatures `signatures`
(`CoveredModule`) and every payload kind `kind` of every constructor payload that the release
cascade frees (`constructor`, `cascades`), the closed calls of `P` over `primitives.call` keep
`CallContractWith` at `State.KindHeap kind`, at the borrow flags and costs of the signatures.

By `callContractWith_closedCall`, whose bodies return by `CoveredRunReady.returnsAt` at the
body ready at the call relation (`CoveredRunReady.withCall`).
-/
theorem CoveredModule.callContractWith
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {kind : CertiLean.Runtime.Payload → Prop} {closures bigs : Bool}
    (constructor : ∀ objectFields usizeFields scalarBytes,
      kind (.constructor objectFields usizeFields scalarBytes))
    (cascades : ∀ payload, kind payload → payload.Cascades closures bigs)
    (module : CoveredModule projectionIds primitives P signatures) :
    CertiLean.Runtime.CallContractWith (CertiLean.Runtime.State.KindHeap kind)
      (signatureFlagsCosts signatures) (signatureObjects signatures)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) :=
  callContractWith_closedCall module.declaration_eq module.primitive module.distinct
    fun _ signature signature_eq R _ contract frame headroom _ _ _ =>
      ((module.ready _ signature signature_eq frame headroom).withCall R).returnsAt constructor
        cascades contract

/--
**The closed calls of a covered module have the covered outcome, for all programs.** For a
covered module `P` over `primitives` with signatures `signatures` (`CoveredModule`), every closed
call of `P` over `primitives.call` of a name that `signatures` maps to `signature` has the outcome
`CoveredCall` of `signature`: it keeps the caller's reads, and from `Entry` for the owned
arguments and a frame, in the heap scope, with the arguments allocated, it is a counted Clight call
run of the generated function and returns at `Entry` for the result and the frame, in the heap
scope, with the room less the cost.

By `Source.closedCall_induction`: a primitive call has no signature (`primitive`); a call of a
declaration of `P` runs the callee's body from the covered fact at its entry
(`CoveredFact.bindParams`, `distinct`), with the calls of the body `CoveredCallRuns` by the
induction hypothesis (`CoveredCallRuns.of_calls`), so `lower_coveredCallClightCallReturn` gives the
run; the return is `CoveredModule.callContractWith` at constructor payloads, at the closed call
of the callee (`Source.closedCall_body`).
-/
theorem CoveredModule.coveredCalls
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures)
    {name : Name} {signature : CountedSignature certified program runtime}
    {values : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (signature_eq : signatures name = some signature)
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave name values state finalState result) :
    CoveredCall projectionIds signature values state finalState result := by
  refine Source.closedCall_induction (rt := Runtime.model primitives)
    (T := fun name values state finalState result =>
      ∀ signature : CountedSignature certified program runtime,
        signatures name = some signature →
          CoveredCall projectionIds signature values state finalState result)
    ?_ ?_ call signature signature_eq
  · intro name values state finalState result primitive signature signature_eq
    rw [module.primitive _ _ _ _ _ primitive] at signature_eq
    cases signature_eq
  · intro R sub inner d member body value values state entryState result bodyState binding
      execution signature signature_eq
    obtain rfl := module.declaration_eq _ signature signature_eq d member rfl
    have code_eq : DeclValue.code body = .code signature.callee.code :=
      value.symm.trans signature.callee.value
    injection code_eq with body_eq
    subst body_eq
    have runs :
        CoveredCallRuns program runtime projectionIds { primitives with call := R } signatures :=
      CoveredCallRuns.of_calls fun signature_eq call => inner _ _ _ _ _ call _ signature_eq
    have bindingWithCall :
        bindParams (Runtime.model { primitives with call := R })
            signature.callee.declaration.params.toList values (Source.Model.enter state) =
          some entryState :=
      (Source.bindParams_withCall (rt := Runtime.model primitives) R _ _ _).trans binding
    refine ⟨fun _ => rfl, fun frame entry scope allocated => ⟨fun typed headroom bounded => ?_,
      fun headroom fits boxedArguments bounded => ?_⟩⟩
    · exact lower_coveredCallClightCallReturn module.input_eq signature.callee
        signature.baseContext_eq runs
        ((module.ready _ signature signature_eq frame headroom).withCall R) bounded typed
        bindingWithCall
        (CoveredFact.bindParams (module.distinct _ _ signature_eq) bindingWithCall entry scope)
        execution
    · have whole :
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave signature.callee.declaration.name values state
            (Source.Model.leave state bodyState) result :=
        Source.closedCall_body member value binding
          (Source.exec_mono (rt := Source.withCall (Runtime.model primitives) R) sub execution)
      have done := module.callContractWith (kind := CertiLean.Runtime.Payload.Constructor)
        (closures := false) (bigs := false) (fun _ _ _ => ⟨_, _, _, rfl⟩)
        (fun _ constructor => .inl constructor) _
        (signature.callee.declaration.params.toList.map (·.borrow)) signature.cost _ _ _ _ frame
        headroom (by simp only [signatureFlagsCosts, signature_eq, Option.map_some]) whole entry
        ⟨scope.1, scope.2.kindHeap⟩ fits allocated
        (by rw [signatureObjects_of_eq signature_eq]; exact boxedArguments) bounded
      rw [signatureObjects_of_eq signature_eq] at done
      exact ⟨done.2.1, done.2.2.1, done.2.2.2.1.cascadeHeap, done.2.2.2.2⟩

/--
**The closed calls of a covered module are covered call runs, for all programs.** For a covered
module `P` over `primitives` with signatures `signatures` (`CoveredModule`), the closed calls of
`P` over `primitives.call` are `CoveredCallRuns` of `signatures` (`CoveredModule.coveredCalls`,
`CoveredCallRuns.of_calls`).
-/
theorem CoveredModule.coveredCallRuns
    {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule projectionIds primitives P signatures) :
    CoveredCallRuns program runtime projectionIds
      { primitives with
        call :=
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave }
      signatures :=
  CoveredCallRuns.of_calls fun signature_eq call => module.coveredCalls signature_eq call

end CertiLean.CompCert.V318.Concrete.Runtime
