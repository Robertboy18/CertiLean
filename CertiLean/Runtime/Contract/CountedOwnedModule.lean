/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Runtime.Contract.CountedOwnedRun

/-!
# The bodies of a module with checked drops at the owned-locals flow

`DropsKeeps.ownedCallRun` runs one body at the facts of the owned-locals flow under a call
relation that keeps the ownership contract. This module closes the knot over a module: the closed
calls of the module keep the contract (`OwnedFlow.callContract_closedCall`), and every call of a
body enters it at the entry premises of the contract.

* `OwnedFlow.CallPre signature objects name values state`: the entry premises of the ownership
  contract at a call of `name` on `values` (`Entry` for the owned arguments and some frame, the
  heap scope, room for the cost of the callee below the largest count, no unboxed scalar at a
  parameter of object type).
* `OwnedFlow.Holds.callPre`: a call `let y := f xs; next` at a state with `OwnedFlow.Holds` is
  entered at `OwnedFlow.CallPre`.
* `ObjectRepresentationReadiness.CodeReady.countedSuffix`,
  `ReturnTypeReadiness.CodeReady.countedSuffix`: the readiness of a code holds at its
  `CountedSuffix`es; `ObjectRepresentationReadiness.CodeReady.constructorArgument`: a variable
  field of a constructor `let` has an object type;
  `ReturnTypeReadiness.CodeReady.objectReturn`: the returned local of a body of object result has
  an object type.
* `OwnedFlow.callTypesCheck`: the Boolean check that the arguments of every call `let` of a body
  have the parameter types of its callee and that its result local has no object type when the
  callee's result has none; `OwnedFlow.callTypesCheck_sound`.
* `DropsKeeps.ownedBodiesRefineOn`: the bodies of a module whose declarations have counted
  signatures, are certified at `counted = true`, pass `ContractLine.checkCountedWith`, and pass
  `ownedFlowCheck` at the costs of their signatures and `OwnedFlow.callTypesCheck`, refine under
  `WithCounts 0 good` from the calls of `OwnedFlow.CallPre` (`BodiesRefineOnEntries`), at the
  primitives with the `Array` and the `Nat` calls.
* `DropsKeeps.ownedModuleCallRefinesAt`: the knot `callsRefineEntriesOn_closeCalls` at those
  bodies: the function of every declaration of such a module refines its body over the closed
  calls of the module from the calls of `OwnedFlow.CallPre`.

All hold for every program, signature, frame and argument list.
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
open CertiLean.EmitC.RuntimeRefinement

/-- `OwnedFlow.CallPre signature objects name values state`: at the borrow flags `flags` and the
cost `cost` that `signature` gives `name`, `state` is at `Entry` for the owned arguments among
`values` (`ownedArguments flags values`) and some frame, in the heap scope (`ChildrenPresent` and
`State.CascadeHeap`), with room for `cost` below the largest count, and `values` hold no unboxed
scalar at the parameters of object type of `objects name` (`ObjectArgumentsBoxed`). It holds at
every name that `signature` does not map. -/
def OwnedFlow.CallPre (signature : Name → Option (List Bool × Nat))
    (objects : Name → List Bool × Bool) (name : Name)
    (values : List CertiLean.Runtime.Value) (state : CertiLean.Runtime.State) : Prop :=
  ∀ flags cost, signature name = some (flags, cost) →
    ∃ frame, CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments flags values ++ frame) state state ∧
      (CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap) ∧
      CountsFit cost state ∧ 1 + cost < 2 ^ 31 ∧
      CertiLean.Runtime.ObjectArgumentsBoxed (objects name).1 values

/-- **A call along the owned-locals flow is entered at its precondition, for all programs.** At
a state with `OwnedFlow.Holds signature context frame` of a call `let y := f xs; next`, the values
of `xs`, with no unboxed scalar at the parameters of object type of `objects f` (`boxed`), satisfy
`OwnedFlow.CallPre signature objects f`: the flow of the call is the `call` constructor (a read
or a constructor is no call), whose consumed locals are owned (`coveredArguments_of_owned`), so the
state is at `Entry` for the owned arguments and, as the frame, the kept locals and `frame`; the
room of the flow is the room beside the cost of the callee. -/
theorem OwnedFlow.Holds.callPre {signature : Name → Option (List Bool × Nat)}
    {objects : Name → List Bool × Bool} {context : Direct.Context}
    {frame : List CertiLean.Runtime.Value} {primitives : CertiLean.Runtime.Primitives}
    {declaration : LetDecl .impure} {next : Code .impure} {callee : Name}
    {arguments : Array (Arg .impure)} {state : CertiLean.Runtime.State}
    {values : List CertiLean.Runtime.Value}
    (holds : OwnedFlow.Holds signature context frame (.let declaration next) state)
    (value_eq : declaration.value = .fap callee arguments)
    (evaluation :
      EvalArgs (CertiLean.Runtime.model primitives) state arguments.toList values)
    (boxed : CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values) :
    OwnedFlow.CallPre signature objects callee values state := by
  obtain ⟨headroom, owned, flow, fact, _, fits, bounded⟩ := holds
  intro flags cost signature_eq
  cases flow with
  | read reads _ _ =>
      rw [value_eq] at reads
      exact reads.elim
  | @call rest cost' _ consumed kept ids flags' _ _ callee' arguments' value_eq' arguments_eq
      signature_eq' consumed_eq ownedIds reorder _ _ =>
      rw [value_eq] at value_eq'
      cases value_eq'
      rw [signature_eq] at signature_eq'
      cases signature_eq'
      rw [arguments_eq] at evaluation
      obtain ⟨ownedValues, _⟩ :=
        coveredArguments_of_owned consumed_eq (fun id member => .inl (ownedIds id member)) fact.1
          evaluation
      have entry :
          CertiLean.Source.Ownership.Invariant.Entry
            ((consumed ++ kept).filterMap state.read ++ frame) state state :=
        fact.1.perm reorder
      rw [List.filterMap_append, List.append_assoc, ← ownedValues] at entry
      exact ⟨_, entry, fact.2, fits.mono (Nat.le_add_left _ _), by omega, boxed⟩
  | ctor value_eq' =>
      rw [value_eq] at value_eq'
      cases value_eq'

/-- A variable argument of a list ready for an object-pointer boundary
(`ObjectArgumentsReady`) has an object type in `context`. -/
theorem _root_.CertiLean.EmitC.ObjectRepresentationReadiness.ObjectArgumentsReady.objectLocal
    {context : Direct.Context} {id : FVarId} {arguments : List (Arg .impure)}
    (ready : ObjectRepresentationReadiness.ObjectArgumentsReady context arguments)
    (member : (.fvar id : Arg .impure) ∈ arguments) :
    ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true := by
  induction ready with
  | nil => exact absurd member List.not_mem_nil
  | erased _ induction =>
      rcases List.mem_cons.mp member with same | rest
      · cases same
      · exact induction rest
  | fvar typeLookup objectType _ induction =>
      rcases List.mem_cons.mp member with same | rest
      · cases same
        exact ⟨_, typeLookup, objectType⟩
      · exact induction rest

/-- The object-representation readiness of a code holds at each of its `CountedSuffix`es. -/
theorem _root_.CertiLean.EmitC.ObjectRepresentationReadiness.CodeReady.countedSuffix
    {context : Direct.Context} {code site : Code .impure}
    (ready : ObjectRepresentationReadiness.CodeReady context code)
    (suffix : CountedSuffix code site) : ObjectRepresentationReadiness.CodeReady context site := by
  induction suffix with
  | refl => exact ready
  | letNext _ induction | incNext _ induction | decNext _ induction | ssetNext _ induction
  | usetNext _ induction =>
      cases ready
      exact induction (by assumption)
  | arm member _ induction =>
      cases ready with
      | cases alternatives =>
          cases alternatives _ member with
          | constructor next => exact induction next
          | default next => exact induction next

/-- **A variable field of a constructor `let` has an object type.** At a `CountedSuffix`
`let y := ctor xs; next` of a code with object-representation readiness, every variable of `xs`
has an object type in `context` (`LetReady.constructorArguments`). -/
theorem _root_.CertiLean.EmitC.ObjectRepresentationReadiness.CodeReady.constructorArgument
    {context : Direct.Context} {code next : Code .impure} {declaration : LetDecl .impure}
    (ready : ObjectRepresentationReadiness.CodeReady context code)
    (suffix : CountedSuffix code (.let declaration next)) {info : CtorInfo}
    {arguments : Array (Arg .impure)} (value_eq : declaration.value = .ctor info arguments)
    {id : FVarId} (member : (.fvar id : Arg .impure) ∈ arguments.toList) :
    ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true := by
  cases ready.countedSuffix suffix with
  | letDecl letReady _ =>
      obtain ⟨objects⟩ := letReady.constructorArguments value_eq
      exact objects.objectLocal member

/-- The return-type readiness of a code holds at each of its `CountedSuffix`es. -/
theorem _root_.CertiLean.EmitC.ReturnTypeReadiness.CodeReady.countedSuffix
    {context : Direct.Context} {resultType : Expr} {code site : Code .impure}
    (ready : ReturnTypeReadiness.CodeReady context resultType code)
    (suffix : CountedSuffix code site) : ReturnTypeReadiness.CodeReady context resultType site := by
  induction suffix with
  | refl => exact ready
  | letNext _ induction | incNext _ induction | decNext _ induction | ssetNext _ induction
  | usetNext _ induction =>
      cases ready
      exact induction (by assumption)
  | arm member _ induction =>
      cases ready with
      | cases alternatives =>
          cases alternatives _ member with
          | constructor next => exact induction next
          | default next => exact induction next

/-- **The returned local of a body of object result has an object type.** At a `CountedSuffix`
`return x` of a code with return-type readiness at a result type with `Direct.isObjectType`, the
type of `x` in `context` emits as the result type, `lean_object *`, so it has
`Direct.isObjectType` (`Direct.isObjectType_of_ofImpureType`). -/
theorem _root_.CertiLean.EmitC.ReturnTypeReadiness.CodeReady.objectReturn
    {context : Direct.Context} {resultType : Expr} {code : Code .impure} {fvarId : FVarId}
    (ready : ReturnTypeReadiness.CodeReady context resultType code)
    (suffix : CountedSuffix code (.return fvarId))
    (objectResult : Direct.isObjectType resultType = true) :
    ∃ type, context.localType fvarId = some type ∧ Direct.isObjectType type = true := by
  cases ready.countedSuffix suffix with
  | «return» returned =>
      obtain ⟨localType, surfaceType, lookup, localEmission, resultEmission⟩ := returned
      rw [Direct.ofImpureType_of_isObjectType _ objectResult] at resultEmission
      cases resultEmission
      exact ⟨localType, lookup, Direct.isObjectType_of_ofImpureType localEmission⟩

/-- `OwnedFlow.callTypesCheck context parameters objects code`: at every `let y := f xs` of
`code` (`ContractLine.countedLets`), the arguments `xs` have the types of the parameters that
`parameters` gives `f` (`CallParameterTypes.check`) and, when `objects f` has no object result,
the type of `y` in `context` is no object type; there is no check at a name that `parameters` does
not map. -/
def OwnedFlow.callTypesCheck (context : Direct.Context)
    (parameters : Name → Option (List (Param .impure))) (objects : Name → List Bool × Bool)
    (code : Code .impure) : Bool :=
  (ContractLine.countedLets code).all fun declaration =>
    match declaration.value with
    | .fap callee arguments =>
        (parameters callee).all fun calleeParameters =>
          CallParameterTypes.check context arguments.toList calleeParameters &&
            ((objects callee).2 ||
              (context.localType declaration.fvarId).all fun type => !Direct.isObjectType type)
    | _ => true

/-- **`OwnedFlow.callTypesCheck` is sound.** At a `CountedSuffix` `let y := f xs; next` of a code
that passes the check, the arguments have the types of the parameters that `parameters` gives `f`
(`CallParameterTypes.of_check`), and `y` is a `ScalarLocal` when `objects f` has no object
result. -/
theorem OwnedFlow.callTypesCheck_sound {context : Direct.Context}
    {parameters : Name → Option (List (Param .impure))} {objects : Name → List Bool × Bool}
    {code next : Code .impure} {declaration : LetDecl .impure}
    (checked : OwnedFlow.callTypesCheck context parameters objects code = true)
    (suffix : CountedSuffix code (.let declaration next)) {callee : Name}
    {arguments : Array (Arg .impure)} (value_eq : declaration.value = .fap callee arguments) :
    ∀ calleeParameters, parameters callee = some calleeParameters →
      CallParameterTypes context arguments.toList calleeParameters ∧
        ((objects callee).2 = false → ScalarLocal context declaration.fvarId) := by
  intro calleeParameters calleeLookup
  have member : declaration ∈ ContractLine.countedLets code :=
    suffix.countedLets_subset (by simp [ContractLine.countedLets])
  have entry := List.all_eq_true.mp checked declaration member
  simp only [value_eq, calleeLookup, Option.all_some, Bool.and_eq_true] at entry
  obtain ⟨parametersChecked, resultChecked⟩ := entry
  refine ⟨CallParameterTypes.of_check _ _ parametersChecked, fun objectResult type lookup => ?_⟩
  rw [objectResult, Bool.false_or, lookup] at resultChecked
  simpa [Option.all] using resultChecked

/--
**The bodies of a module with checked drops refine at the owned-locals flow, from the entry
premises of the ownership contract.**

For a tie `good` with the laws of the drops (`keeps`, `DropsKeeps`), a checked program assembled
from `certified` (`checkedProgramInput`), counted signatures `signatures` such that every
declaration of `P` has a signature whose callee is the declaration, is emitted in the context of
`resolved`, is the function that `functions` maps its name to, and has a body certified at
`counted = true`, with no once read and no self tail call, at the same `drops` (`callees`), whose
bodies pass `ContractLine.checkCountedWith drops excluded checked` (`lines`), with the premises of
`OwnedFlow.callContract_closedCall` at the primitives with the `Array` and the `Nat` calls
(`decrementRefinement`, `primitive`; the declaration of each signature, from `callees`; the flow
of each body, by `ownedFlowCheck_sound` from `ownedFlowCheck` at the cost of its signature,
`flowsChecked`; the types of the calls, from bodies that pass `OwnedFlow.callTypesCheck` at the
parameters and the results of the signatures, `callsTyped`, give the scalar results and, at the
parameters of the callees, the boxed arguments; the distinct parameters, the object types of the
constructor fields and of the returned locals come from the readiness of each generated callee:
`parametersNodup`,
`ObjectRepresentationReadiness.CodeReady.constructorArgument`,
`ReturnTypeReadiness.CodeReady.objectReturn`), lowered functions that map no name of the `Nat`
table (`natFunctions`), and calls of the `Array` and the `Nat` tables that refine under
`WithCounts 0 good` at every call relation within the closed calls of `P` (`arrays`, `nats`): the
bodies of `P` refine under `WithCounts 0 good` from the calls of
`OwnedFlow.CallPre (signatureFlagsCosts signatures) (signatureObjects signatures)` at the
primitives with the `Array` and the `Nat` calls, from the arguments of their parameters that are
not void (`BodiesRefineOnEntries`).

Each body is `DropsKeeps.ownedCallRun`, under the call contract of the closed calls
(`OwnedFlow.callContract_closedCall`), entered at `OwnedFlow.Holds` from the frame of
`OwnedFlow.CallPre` (`CoveredFact.bindParams`, `ObjectLocalsBoxed.bindParams` at the types of the
parameters), whose calls are entered at `OwnedFlow.CallPre` with the boxed arguments of `boxed`
(`OwnedFlow.Holds.callPre`; `OwnedFlow.Holds.objectArgumentsBoxed` at the checked types, and no
object parameter at a name without a signature). It holds for every program.
-/
theorem DropsKeeps.ownedBodiesRefineOn
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : CertiLean.Runtime.Primitives} {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    {signatures : Name → Option (CountedSignature certified program runtime)} {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
        signature.callee.declaration = d ∧
        signature.callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some signature.callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P primitives functions
          signature.callee true [] [] false drops signature.callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.withArrayCalls.withNatCalls.call name arguments state finalState result →
          signatures name = none)
    (flowsChecked :
      ∀ name signature, signatures name = some signature →
        ∃ fuel, ownedFlowCheck (signatureFlagsCosts signatures) fuel
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = some signature.cost)
    (callsTyped :
      ∀ name signature, signatures name = some signature →
        OwnedFlow.callTypesCheck signature.callee.directContext
          (fun callee => (signatures callee).map fun calleeSignature =>
            calleeSignature.callee.declaration.params.toList)
          (signatureObjects signatures) signature.callee.code = true)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (arrays :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
            name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P primitives directContext caller R)
    (nats :
      ∀ R : Source.CallRel (CertiLean.Runtime.model primitives),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall (rt := CertiLean.Runtime.model primitives) P
            primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave
            name arguments state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P primitives
            directContext caller R) :
    BodiesRefineOnEntries
      (OwnedFlow.CallPre (signatureFlagsCosts signatures) (signatureObjects signatures))
      (WithCounts 0 good) program runtime projectionIds P primitives.withArrayCalls.withNatCalls
      functions := by
  have declaration_eq :
      ∀ name signature, signatures name = some signature →
        ∀ d ∈ P, d.name = name → d = signature.callee.declaration := by
    intro name signature signature_eq d member named
    obtain ⟨found, found_eq, declaration_eq, -⟩ := callees d member
    rw [named, signature_eq] at found_eq
    cases found_eq
    exact declaration_eq.symm
  have flows :
      ∀ name signature, signatures name = some signature →
        OwnedFlow (signatureFlagsCosts signatures) signature.cost
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code := fun name signature signature_eq =>
    let ⟨_, checked⟩ := flowsChecked name signature signature_eq
    ownedFlowCheck_sound checked
  have callTypes :
      ∀ name signature, signatures name = some signature →
        ∀ {declaration : LetDecl .impure} {next : Code .impure},
          CountedSuffix signature.callee.code (.let declaration next) →
            ∀ callee arguments, declaration.value = .fap callee arguments →
              ∀ calleeSignature, signatures callee = some calleeSignature →
                CallParameterTypes signature.callee.directContext arguments.toList
                  calleeSignature.callee.declaration.params.toList :=
    fun name signature signature_eq _ _ suffix _ _ value_eq calleeSignature calleeLookup =>
      (OwnedFlow.callTypesCheck_sound (callsTyped name signature signature_eq) suffix
        value_eq calleeSignature.callee.declaration.params.toList
        (by simp only [calleeLookup, Option.map_some])).1
  have boxed :
      ∀ name signature, signatures name = some signature →
        ∀ (R : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
            CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
          (frame : List CertiLean.Runtime.Value) {declaration : LetDecl .impure}
          {next : Code .impure},
          CountedSuffix signature.callee.code (.let declaration next) →
            ∀ ⦃state : CertiLean.Runtime.State⦄,
              OwnedFlow.Holds (signatureFlagsCosts signatures) signature.callee.directContext
                  frame (.let declaration next) state →
              ∀ callee arguments values, declaration.value = .fap callee arguments →
                EvalArgs (CertiLean.Runtime.model { primitives with call := R }) state
                    arguments.toList values →
                  CertiLean.Runtime.ObjectArgumentsBoxed
                    (signatureObjects signatures callee).1 values := by
    intro name signature signature_eq R frame declaration next suffix state holds callee arguments
      values value_eq evaluation
    cases calleeLookup : signatures callee with
    | none =>
      intro argument member
      simp only [signatureObjects, calleeLookup] at member
      exact absurd member List.not_mem_nil
    | some calleeSignature =>
      rw [signatureObjects_of_eq calleeLookup]
      exact holds.objectArgumentsBoxed value_eq
        (callTypes name signature signature_eq suffix callee arguments value_eq calleeSignature
          calleeLookup)
        evaluation
  have resultScalar :
      ∀ name signature, signatures name = some signature →
        ∀ {declaration : LetDecl .impure} {next : Code .impure},
          CountedSuffix signature.callee.code (.let declaration next) →
            ∀ callee arguments, declaration.value = .fap callee arguments →
              (signatureFlagsCosts signatures callee).isSome = true →
                (signatureObjects signatures callee).2 = false →
                  ScalarLocal signature.callee.directContext declaration.fvarId := by
    intro name signature signature_eq _ _ suffix callee _ value_eq withSignature
    obtain ⟨calleeSignature, calleeLookup⟩ :
        ∃ calleeSignature, signatures callee = some calleeSignature := by
      simpa [signatureFlagsCosts, Option.isSome_iff_exists] using withSignature
    exact (OwnedFlow.callTypesCheck_sound (callsTyped name signature signature_eq) suffix
      value_eq calleeSignature.callee.declaration.params.toList
        (by simp only [calleeLookup, Option.map_some])).2
  have distinct :
      ∀ name signature, signatures name = some signature →
        (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup :=
    fun _ signature _ => signature.callee.parametersNodup
  have objectTypes :
      ∀ name signature, signatures name = some signature →
        ∀ {declaration : LetDecl .impure} {next : Code .impure},
          CountedSuffix signature.callee.code (.let declaration next) →
            ∀ info arguments, declaration.value = .ctor info arguments →
              ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
                ∃ type, signature.callee.directContext.localType id = some type ∧
                  Direct.isObjectType type = true :=
    fun _ signature _ _ _ suffix _ _ value_eq _ member =>
      signature.callee.objectRepresentationsReady.constructorArgument suffix value_eq member
  have resultObject :
      ∀ name signature, signatures name = some signature →
        ∀ {fvarId : FVarId}, CountedSuffix signature.callee.code (.return fvarId) →
          Direct.isObjectType signature.callee.declaration.type = true →
            ∃ type, signature.callee.directContext.localType fvarId = some type ∧
              Direct.isObjectType type = true :=
    fun _ signature _ _ suffix objectResult =>
      signature.callee.returnTypesReady.objectReturn suffix objectResult
  have bindParams_eq := Source.bindParams_withCall (rt := CertiLean.Runtime.model primitives)
    primitives.withArrayCalls.withNatCalls.call
  have contract :=
    OwnedFlow.callContract_closedCall (primitives := primitives.withArrayCalls.withNatCalls)
      ⟨decrementRefinement.decrement, decrementRefinement.delete⟩ declaration_eq primitive
      distinct flows boxed resultScalar objectTypes resultObject
  intro R closed refined entries d member code value function mapped arguments state boundState
    result bodyState parameters held bound execution
  have closedAt :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := CertiLean.Runtime.model primitives) P
          primitives.withArrayCalls.withNatCalls.call Source.Model.enter Source.Model.leave name
          arguments state finalState result :=
    fun _ _ _ _ _ called R' prim body =>
      closed _ _ _ _ _ called R' prim fun d member code value _ _ _ _ _ bound =>
        body d member code value _ _ _ _ _ ((bindParams_eq _ _ _).symm.trans bound)
  obtain ⟨signature, signature_eq, rfl, baseContext_eq, functionLookup, bodyReady⟩ :=
    callees d member
  cases Option.some.inj (functionLookup.symm.trans mapped)
  cases value.symm.trans signature.callee.value
  have flags_eq :
      signatureFlagsCosts signatures signature.callee.declaration.name =
        some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
    simp only [signatureFlagsCosts, signature_eq, Option.map_some]
  obtain ⟨frame, entry, scope, fits, bounded, boxedArguments⟩ := held _ _ flags_eq
  rw [signatureObjects_of_eq signature_eq] at boxedArguments
  have boundAt := (bindParams_eq _ _ _).symm.trans bound
  exact keeps.ownedCallRun (frame := frame) (context := signature.callee.directContext)
    checkedProgramInput baseContext_eq bodyReady (lines _ member _ signature.callee.value)
    closedAt (arrays R closedAt _ _) (nats R closedAt _ _)
    (fun name _ _ _ _ _ found outside called =>
      Source.Model.CallTable.call_of_withTable (T := Source.Model.NatCallOp.table)
        (fun op same => by
          change op.name = _ at same; subst same; rw [natFunctions op] at found; cases found)
        (Source.prim_of_closedCall_outside outside (closedAt _ _ _ _ _ called)))
    (fun callee flags cost values state finalState result frame headroom flags_eq called =>
      contract callee flags cost values state finalState result frame headroom flags_eq
        (closed _ _ _ _ _ called))
    (boxed _ signature signature_eq R frame) (resultScalar _ signature signature_eq)
    (objectTypes _ signature signature_eq)
    (fun suffix _ _ value_eq _ _ holds evaluation =>
      holds.callPre value_eq evaluation
        (boxed _ signature signature_eq R frame suffix holds _ _ _ value_eq evaluation))
    refined entries parameters boundAt
    (fun _ =>
      ⟨signature.cost, _, flows _ signature signature_eq,
        CoveredFact.bindParams (distinct _ signature signature_eq) boundAt entry scope,
        ObjectLocalsBoxed.bindParams (distinct _ signature signature_eq)
          signature.callee.parameterTypes
          (fun _ member => (CertiLean.Runtime.ownedArguments_sublist _ _).subset member)
          boxedArguments boundAt,
        fun address object lookup => fits address object (by
          have same : _ = state.heap :=
            (CertiLean.Runtime.State.heap_next_of_bindParams boundAt).1
          rw [← same]
          exact lookup),
        bounded⟩)
    execution

/-- **The members of a module at the owned-locals flow refine from the entry premises of the
ownership contract, for all programs.** For a tie `good` with the laws of the drops (`keeps`) and
a module `P` whose declarations have the premises of `DropsKeeps.ownedBodiesRefineOn` over the
source primitives with the partial applications at the arities of `P` (`callees`, `lines`,
`primitive`, `flowsChecked`, `callsTyped`, `natFunctions`, `arrays`, `nats`), that declares no
name of a modeled extern (`notExtern`), at a function map with no name of an operation of the
`Array` table (`notArray`), whose modeled extern calls refine from the calls of
`OwnedFlow.CallPre` (`primitiveRuns`): for every declaration of `P` with the body `code` whose
name `functions` maps to `function`, every terminating run of `code` over the closed calls of `P`
at the source primitives with the `Array` and the `Nat` calls, entered with arguments of the
parameter types at which `OwnedFlow.CallPre` holds, is a `ClightCallRunAt (WithCounts 0 good)` of
`function` from the arguments of the parameters that are not void (`nonvoidEntries`). The knot is
`callsRefineEntriesOn_closeCalls` at the bodies of `DropsKeeps.ownedBodiesRefineOn`; a call of a
modeled extern refines by `primitiveRuns` (`CallsRefineOn.entries`, `primsCall_outside`), a call
of the `Array` or the `Nat` table because `functions` maps none of its names, and each C function
has one parameter per non-void parameter (`GeneratedCallee.parameters_length`). -/
theorem DropsKeeps.ownedModuleCallRefinesAt
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {functions : Name → Option Clight.Function}
    {good : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (keeps : DropsKeeps projectionIds good)
    (checkedProgramInput : program.input = certified.program)
    {signatures : Name → Option (CountedSignature certified program runtime)} {drops : Bool}
    (callees :
      ∀ d ∈ P, ∃ signature, signatures d.name = some signature ∧
        signature.callee.declaration = d ∧
        signature.callee.baseContext = resolved.context runtimeBoundary ∧
        functions d.name = some signature.callee.lowered.function ∧
        CalleeBodyReadyWith certified program runtime projectionIds P
          (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) functions
          signature.callee true [] [] false drops signature.callee.code)
    {checked : List (Decl .impure)} {excluded : List Name}
    (lines :
      ∀ d ∈ P, ∀ code, d.value = .code code →
        ContractLine.checkCountedWith drops excluded checked code = true)
    (primitive :
      ∀ name arguments state finalState result,
        (Source.Model.prims.withPartialApply
            (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
          name arguments state finalState result →
          signatures name = none)
    (flowsChecked :
      ∀ name signature, signatures name = some signature →
        ∃ fuel, ownedFlowCheck (signatureFlagsCosts signatures) fuel
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code = some signature.cost)
    (callsTyped :
      ∀ name signature, signatures name = some signature →
        OwnedFlow.callTypesCheck signature.callee.directContext
          (fun callee => (signatures callee).map fun calleeSignature =>
            calleeSignature.callee.declaration.params.toList)
          (signatureObjects signatures) signature.callee.code = true)
    (natFunctions : ∀ op : Source.Model.NatCallOp, functions op.name = none)
    (arrays :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          TableCallsRefineAt Source.Model.ArrayOp.table (WithCounts 0 good) program runtime
            projectionIds P (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))
            directContext caller R)
    (nats :
      ∀ R : Source.CallRel
          (CertiLean.Runtime.model (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))),
        (∀ name arguments state finalState result, R name arguments state finalState result →
          Source.closedCall
            (rt := CertiLean.Runtime.model
              (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P))) P
            (Source.Model.prims.withPartialApply
              (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls.call
            Source.Model.enter Source.Model.leave name arguments state finalState result) →
        ∀ directContext caller,
          NatCallsRefineAt (WithCounts 0 good) program runtime projectionIds P
            (Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)) directContext caller R)
    (primitiveRuns :
      CallsRefineOn
        (OwnedFlow.CallPre (signatureFlagsCosts signatures) (signatureObjects signatures))
        (WithCounts 0 good) program runtime projectionIds P functions Source.Model.prims.call)
    (notExtern : ∀ d ∈ P, d.name ∉ Source.primNames)
    (notArray : ∀ op : Source.Model.ArrayOp, functions op.name = none)
    {declaration : Decl .impure} (member : declaration ∈ P) {code : Code .impure}
    (value : declaration.value = .code code) {function : Clight.Function}
    (mapped : functions declaration.name = some function) :
    ∀ arguments state entryState result bodyState,
      ParametersTyped declaration.params.toList arguments →
      OwnedFlow.CallPre (signatureFlagsCosts signatures) (signatureObjects signatures)
        declaration.name arguments state →
      bindParams
          (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.withNatCalls.closeCalls P))
          declaration.params.toList arguments (Source.Model.enter state) = some entryState →
      Exec (CertiLean.Runtime.model (Source.Model.prims.withArrayCalls.withNatCalls.closeCalls P))
          .empty entryState code (.returned result bodyState) →
      ClightCallRunAt (WithCounts 0 good) program runtime projectionIds function
        (GeneratedValueType · declaration.type) (nonvoidEntries declaration.params.toList arguments)
        state (Source.Model.leave state bodyState) result := by
  have length : ∀ d ∈ P, ∀ function, functions d.name = some function →
      (d.params.toList.filter fun parameter => !parameter.type.isVoid).length =
        function.parameters.length := fun d member _ mapped => by
    obtain ⟨signature, -, rfl, -, functionLookup, -⟩ := callees d member
    cases Option.some.inj (functionLookup.symm.trans mapped)
    exact signature.callee.parameters_length
  have bodies := keeps.ownedBodiesRefineOn checkedProgramInput callees lines
    ⟨Source.Model.prims_decrementRefinement.decrement,
      Source.Model.prims_decrementRefinement.delete⟩
    primitive flowsChecked callsTyped natFunctions arrays nats
  have entries :=
    callsRefineEntriesOn_closeCalls (primitives := Source.Model.prims.withArrayCalls.withNatCalls)
      (fun name arguments state finalState result typedCall function found => by
        rcases typedCall.2 with (prim | ⟨op, named, -⟩) | ⟨op, named, -⟩
        · exact primitiveRuns.entries (primsCall_outside notExtern) name arguments state
            finalState result ⟨typedCall.1, prim⟩ function found
        · change op.name = _ at named
          rw [← named, notArray op] at found
          cases found
        · change op.name = _ at named
          rw [← named, natFunctions op] at found
          cases found)
      length bodies
  intro arguments state entryState result bodyState typed holds bound execution
  exact bodies (Source.Model.prims.withArrayCalls.withNatCalls.closeCalls P).call
    (fun _ _ _ _ _ call => call) (CallsRefineOn.ofEntries length entries) entries declaration
    member code value function mapped arguments state entryState result bodyState typed holds
    ((Source.bindParams_withCall
      (rt := CertiLean.Runtime.model
        ((Source.Model.prims.withPartialApply (GlobalInfo.ofDecls P)).withArrayCalls.withNatCalls))
      (Source.Model.prims.withArrayCalls.withNatCalls.closeCalls P).call _ _ _).symm.trans bound)
    execution

end CertiLean.CompCert.V318.Concrete.Runtime
