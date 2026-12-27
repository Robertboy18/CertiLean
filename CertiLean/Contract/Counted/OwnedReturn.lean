/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Contract.Counted.OwnedFlow
public import CertiLean.Simulation.Concrete.Heap.OwnedFlowCheck

import all Lean.Compiler.LCNF.Basic

/-!
# The return of a body along the owned-locals flow

The source half of a call at the owned-locals flow: a run of a body with an `OwnedFlow` returns
its result as one owned reference to the caller, keeps the heap scope, and leaves the room that
the caller kept beside the headroom of the flow.

* `CountedSuffix.cases_arm`: every alternative of a `cases` suffix is a suffix.
* `OwnedFlow.returns`: a run, in every join environment, of a `CountedSuffix` of a code `top`
  with an `OwnedFlow` at headroom `headroom`, from the covered fact (`CoveredFact frame owned`)
  with room for `extra + headroom` below the largest count, that returns `result` in
  `finalState`, ends at `Entry` for `result` and `frame` (at `finalState` itself), in the heap
  scope (`ChildrenPresent` and `State.CascadeHeap`), with room for `extra`, and returns no
  unboxed scalar when `objectResult` holds. Its premises: the decrement contract of the primitives
  (`DecrementRefinement`), the ownership contract of the calls (`CallContract`), and, at the
  `let`s and `return`s of the suffixes of `top` and at the states with `OwnedFlow.Holds` there,
  the boxed arguments of the calls, the scalar type of the call results that are no objects, the
  object types of the constructor arguments, and the object type of the returned locals
  (`resultObject`). The owned locals of object type hold no unboxed scalar at the start
  (`ObjectLocalsBoxed`), and the flow keeps it.
* `OwnedFlow.returns_of_check`: the same from a code that `ownedFlowCheck` accepts at the cost
  `cost`, at room for `headroom + cost`, ending with room for `headroom`: the arithmetic of
  `CertiLean.Runtime.CallContract` at a callee of cost `cost`.
* `OwnedFlow.callContract_closedCall`: the closed calls of a module whose bodies have an
  `OwnedFlow` at the costs of their signatures keep `CertiLean.Runtime.CallContract`, from the
  premises of `OwnedFlow.returns` at each body.

All hold for every program, signature, frame, code and state.
-/

@[expose] public section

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

/-- Every alternative of a `cases` that is a `CountedSuffix` of `code` is one too. -/
theorem CountedSuffix.cases_arm {code : Code .impure} {switch : Cases .impure}
    {alternative : Alt .impure} (suffix : CountedSuffix code (.cases switch))
    (member : alternative ∈ switch.alts.toList) : CountedSuffix code alternative.getCode := by
  obtain ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩ := switch
  exact suffix.trans (.arm member .refl)

/-- **The source half of a call along the owned-locals flow, for all programs.** A run of a
`CountedSuffix` `code` of `top` with `OwnedFlow signature headroom owned code`, from the covered
fact of `owned` and the frame `frame` with room for `extra + headroom` below the largest count,
that returns `result` in `finalState`, ends at `Entry` for `result` and `frame`, with
`ChildrenPresent` and `State.CascadeHeap`, with room for `extra`, and with no unboxed scalar as
the result when `objectResult` holds, under the decrement contract of `primitives`
(`decrementRefinement`), the ownership contract of its calls (`contract`), and the premises at
the suffixes of `top` and the states with `OwnedFlow.Holds` there: `boxed`, `resultScalar` and
`objectTypes` of `CountedSites.of_ownedFlow`, and `resultObject` at the `return`s, from a state
whose owned locals of object type hold no unboxed scalar (`ownedBoxed`).

By induction on the flow, inverting the run at each node: the `return` of an owned local by
`OwnedLocalsCovered.returned`, the `inc` by `OwnedLocalsCovered.increment` and
`CountsFit.increment`, the `dec` by `CoveredFact.decrement` and `CountsFit.decrement`, the
persistent nodes keep the state, a read `let` keeps it (`ReadLet.evalLet`), the call by
`OwnedLocalsCovered.call_frameWith` at the cost of the callee, the constructor by
`CoveredFact.constructorLet` and `CountsFit.allocateConstructor`, the stores by
`CoveredFact.scalarSet` and `CoveredFact.usizeSet`, and `cases` by its selected arm; the owned
locals stay boxed by `ObjectLocalsBoxed.write` at a call result (scalar by `resultScalar`, or no
scalar by the contract) and a constructor, and the returned local is boxed by its object type. -/
theorem OwnedFlow.returns {signature : Name → Option (List Bool × Nat)}
    {frame : List CertiLean.Runtime.Value} {objects : Name → List Bool × Bool}
    {primitives : CertiLean.Runtime.Primitives} {context : Direct.Context}
    {top : Code .impure} {objectResult : Bool} {extra : Nat} {joins : JoinEnv}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (boxed : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix top (.let declaration next) →
        ∀ ⦃state : CertiLean.Runtime.State⦄,
          OwnedFlow.Holds signature context frame (.let declaration next) state →
          ∀ callee arguments values, declaration.value = .fap callee arguments →
            EvalArgs (CertiLean.Runtime.model primitives) state arguments.toList values →
              CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values)
    (resultScalar : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix top (.let declaration next) →
        ∀ callee arguments, declaration.value = .fap callee arguments →
          (signature callee).isSome = true → (objects callee).2 = false →
            ScalarLocal context declaration.fvarId)
    (objectTypes : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix top (.let declaration next) →
        ∀ info arguments, declaration.value = .ctor info arguments →
          ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
            ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true)
    (resultObject : ∀ {fvarId : FVarId}, CountedSuffix top (.return fvarId) →
      objectResult = true →
        ∃ type, context.localType fvarId = some type ∧ Direct.isObjectType type = true)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (flow : OwnedFlow signature headroom owned code) (suffix : CountedSuffix top code)
    (fact : CoveredFact frame owned state) (ownedBoxed : ObjectLocalsBoxed context owned state)
    (fits : CountsFit (extra + headroom) state)
    (bounded : 1 + (extra + headroom) < 2 ^ 31)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit extra finalState ∧
      (objectResult = true → ∀ scalar, result ≠ .scalar scalar) := by
  induction flow generalizing state with
  | @«return» rest _ fvarId owned_mem =>
      obtain ⟨value, read, returned⟩ := (Exec.return_iff _ _ _ _ _).mp execution
      have read : state.read fvarId = some value := read
      cases returned
      exact ⟨fact.1.returned owned_mem read, fact.2.1, fact.2.2,
        fits.mono (Nat.le_add_right extra rest),
        fun objectResult scalar isScalar => by
          obtain ⟨type, lookup, objectType⟩ := resultObject suffix objectResult
          subst isScalar
          have scalarType := ownedBoxed owned_mem read lookup
          rw [objectType] at scalarType
          cases scalarType⟩
  | unreach type => cases (Exec.unreachable_iff _ _ _ _ _).mp execution
  | @inc rest _ objectId count check next _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      rw [← Nat.add_assoc] at fits bounded
      have room : CountsFit count state := fits.mono (Nat.le_add_left count (extra + rest))
      exact ih (suffix.trans (.incNext .refl))
        ⟨fact.1.increment read step, fact.2.1.increment step,
          fact.2.2.increment step fun address object references _ lookup single => by
            have own := room address object lookup
            rw [single] at own
            exact own⟩
        (ownedBoxed.increment read step) (fits.increment step) (by omega) nextExecution
  | @dec _ _ _ objectId _ _ reorder _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := decrementRefinement.decrement step
      exact ih (suffix.trans (.decNext .refl)) (fact.decrement reorder read step)
        ((ownedBoxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.decrement step) bounded nextExecution
  | persistentInc _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      cases step
      exact ih (suffix.trans (.incNext .refl)) fact ownedBoxed fits bounded nextExecution
  | persistentDec _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      cases decrementRefinement.decrement step
      exact ih (suffix.trans (.decNext .refl)) fact ownedBoxed fits bounded nextExecution
  | read reads fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain rfl := reads.evalLet evaluation
      exact ih (suffix.trans (.letNext .refl))
        ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩ (ownedBoxed.write_fresh fresh)
        (fits.write _ _) bounded nextExecution
  | @call rest cost _ consumed kept ids flags declaration next callee arguments value_eq
      arguments_eq signature_eq consumed_eq ownedIds reorder fresh nextFlow ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have holds : OwnedFlow.Holds signature context frame (.let declaration next) state :=
        ⟨extra + (rest + cost), _,
          (OwnedFlow.call value_eq arguments_eq signature_eq consumed_eq ownedIds reorder fresh
            nextFlow).mono (Nat.le_add_left _ _), fact, ownedBoxed, fits, bounded⟩
      rw [value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      have boxedArguments :=
        boxed suffix holds callee arguments values value_eq argumentsEvaluation
      rw [arguments_eq] at argumentsEvaluation
      obtain ⟨ownedValues, allocated⟩ :=
        coveredArguments_of_owned consumed_eq (fun id member => .inl (ownedIds id member)) fact.1
          argumentsEvaluation
      rw [← Nat.add_assoc] at fits
      obtain ⟨covered, children, cascade, fits', reads, boxedResult⟩ :=
        (fact.1.perm reorder).call_frameWith contract (fun _ _ _ heap => heap.write _ _)
          signature_eq fact.2 fits ownedValues allocated boxedArguments (by omega) called fresh
      exact ih (suffix.trans (.letNext .refl)) ⟨covered, children, cascade⟩
        (((ownedBoxed.of_read reads).subset fun _ member =>
            reorder.symm.subset (List.mem_append_right _ member)).write
          (by
            intro scalar type isScalar lookup
            cases objectResult : (objects callee).2
            · exact resultScalar suffix callee arguments value_eq (by rw [signature_eq]; rfl)
                objectResult type lookup
            · exact absurd isScalar (boxedResult objectResult scalar)))
        fits' (by omega) nextExecution
  | @ctor _ _ consumed kept declaration next info arguments value_eq arguments_eq reference
      reorder fresh nextFlow ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have holds : OwnedFlow.Holds signature context frame (.let declaration next) state :=
        ⟨extra + _, _,
          (OwnedFlow.ctor value_eq arguments_eq reference reorder fresh nextFlow).mono
            (Nat.le_add_left _ _), fact, ownedBoxed, fits, bounded⟩
      have fact' :=
        fact.constructorLet (directContext := context) value_eq arguments_eq reference
          (fun id member => objectTypes suffix info arguments value_eq id
            (arguments_eq ▸ List.mem_map_of_mem member))
          reorder fresh ownedBoxed evaluation
      rw [value_eq] at evaluation
      obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference evaluation
      exact ih (suffix.trans (.letNext .refl)) fact'
        (((ownedBoxed.of_read (CertiLean.Runtime.State.read_allocateConstructor state info
            values)).subset fun _ member =>
          reorder.symm.subset (List.mem_append_right _ member)).write
          (fun isScalar _ => by cases isScalar))
        ((fits.allocateConstructor bounded info values).write _ _) bounded nextExecution
  | cases _ ih =>
      obtain ⟨_, _, _, _, _, selection, bodyExecution⟩ :=
        (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact ih alternative member (suffix.cases_arm member) fact ownedBoxed fits bounded
        bodyExecution
  | sset _ ih =>
      obtain ⟨object, value, later, _, _, step, nextExecution⟩ :=
        (Exec.scalarSet_iff _ _ _ _ _ _ _ _ _ _).mp execution
      exact ih (suffix.trans (.ssetNext .refl)) (fact.scalarSet step)
        (ownedBoxed.of_read step.preserves_read) (fits.scalarSet step) bounded nextExecution
  | uset _ ih =>
      obtain ⟨object, value, later, _, _, step, nextExecution⟩ :=
        (Exec.usizeSet_iff _ _ _ _ _ _ _ _).mp execution
      exact ih (suffix.trans (.usetNext .refl)) (fact.usizeSet step)
        (ownedBoxed.of_read step.preserves_read) (fits.usizeSet step) bounded nextExecution

/-- **The source half of a call from the check, for all programs.** A code `code` that
`ownedFlowCheck` accepts on `owned` at the cost `cost` (`checked`), run from the covered fact of
`owned` and `frame`, with no unboxed scalar in an owned local of object type, with room for
`headroom + cost` below the largest count, returns `result` at `Entry` for `result` and `frame`,
in the heap scope, with room for `headroom`, and with no unboxed scalar as the result when
`objectResult` holds: `OwnedFlow.returns` at `top := code`, `extra := headroom` and the flow of
`ownedFlowCheck_sound`. -/
theorem OwnedFlow.returns_of_check {signature : Name → Option (List Bool × Nat)}
    {frame : List CertiLean.Runtime.Value} {objects : Name → List Bool × Bool}
    {primitives : CertiLean.Runtime.Primitives} {context : Direct.Context}
    {code : Code .impure} {objectResult : Bool} {joins : JoinEnv}
    {fuel cost headroom : Nat} {owned : List FVarId}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (contract : CertiLean.Runtime.CallContract signature objects primitives.call)
    (boxed : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        ∀ ⦃state : CertiLean.Runtime.State⦄,
          OwnedFlow.Holds signature context frame (.let declaration next) state →
          ∀ callee arguments values, declaration.value = .fap callee arguments →
            EvalArgs (CertiLean.Runtime.model primitives) state arguments.toList values →
              CertiLean.Runtime.ObjectArgumentsBoxed (objects callee).1 values)
    (resultScalar : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        ∀ callee arguments, declaration.value = .fap callee arguments →
          (signature callee).isSome = true → (objects callee).2 = false →
            ScalarLocal context declaration.fvarId)
    (objectTypes : ∀ {declaration : LetDecl .impure} {next : Code .impure},
      CountedSuffix code (.let declaration next) →
        ∀ info arguments, declaration.value = .ctor info arguments →
          ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
            ∃ type, context.localType id = some type ∧ Direct.isObjectType type = true)
    (resultObject : ∀ {fvarId : FVarId}, CountedSuffix code (.return fvarId) →
      objectResult = true →
        ∃ type, context.localType fvarId = some type ∧ Direct.isObjectType type = true)
    (checked : ownedFlowCheck signature fuel owned code = some cost)
    (fact : CoveredFact frame owned state) (ownedBoxed : ObjectLocalsBoxed context owned state)
    (fits : CountsFit (headroom + cost) state)
    (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (execution :
      Exec (CertiLean.Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit headroom finalState ∧
      (objectResult = true → ∀ scalar, result ≠ .scalar scalar) :=
  OwnedFlow.returns decrementRefinement contract boxed resultScalar objectTypes resultObject
    (ownedFlowCheck_sound checked) .refl fact ownedBoxed fits bounded execution

/-- **The closed calls of a module along the owned-locals flow keep the call contract, for all
programs.** For a module `P` over `primitives` with signatures `signatures` whose declarations
with a signature's name are its callee's declaration (`declaration_eq`), whose primitive calls
have no signature (`primitive`), whose callees have distinct parameter names (`distinct`), whose
bodies have an `OwnedFlow` at the borrow flags and costs of the signatures, from their owned
parameters, at the cost of their signature (`flows`; `ownedFlowCheck_sound` and `OwnedFlow.mono`
from a check), and, at every call relation `R` and caller frame `frame`, the premises of
`OwnedFlow.returns` at the body of each callee in its context, with the object result of its type
(`boxed`, `resultScalar`, `objectTypes`, `resultObject`), under the decrement contract of
`primitives` (`decrementRefinement`): the closed calls of `P` over `primitives.call` keep
`CallContract` at the borrow flags and costs of the signatures.

By `callContractWith_closedCall` at constructor payloads (`State.KindHeap.cascadeHeap`,
`State.CascadeHeap.kindHeap`, `CallContractWith.imp`), whose bodies return by `OwnedFlow.returns`
with the caller's room `headroom` as `extra`. -/
theorem OwnedFlow.callContract_closedCall
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : CertiLean.Runtime.Primitives} {P : List (Decl .impure)}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (declaration_eq :
      ∀ name signature, signatures name = some signature →
        ∀ d ∈ P, d.name = name → d = signature.callee.declaration)
    (primitive :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → signatures name = none)
    (distinct :
      ∀ name signature, signatures name = some signature →
        (signature.callee.declaration.params.toList.map (·.fvarId.name)).Nodup)
    (flows :
      ∀ name signature, signatures name = some signature →
        OwnedFlow (signatureFlagsCosts signatures) signature.cost
          (CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow))
            (signature.callee.declaration.params.toList.map (·.fvarId)))
          signature.callee.code)
    (boxed :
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
                    (signatureObjects signatures callee).1 values)
    (resultScalar :
      ∀ name signature, signatures name = some signature →
        ∀ {declaration : LetDecl .impure} {next : Code .impure},
          CountedSuffix signature.callee.code (.let declaration next) →
            ∀ callee arguments, declaration.value = .fap callee arguments →
              (signatureFlagsCosts signatures callee).isSome = true →
                (signatureObjects signatures callee).2 = false →
                  ScalarLocal signature.callee.directContext declaration.fvarId)
    (objectTypes :
      ∀ name signature, signatures name = some signature →
        ∀ {declaration : LetDecl .impure} {next : Code .impure},
          CountedSuffix signature.callee.code (.let declaration next) →
            ∀ info arguments, declaration.value = .ctor info arguments →
              ∀ id, (.fvar id : Arg .impure) ∈ arguments.toList →
                ∃ type, signature.callee.directContext.localType id = some type ∧
                  Direct.isObjectType type = true)
    (resultObject :
      ∀ name signature, signatures name = some signature →
        ∀ {fvarId : FVarId}, CountedSuffix signature.callee.code (.return fvarId) →
          Direct.isObjectType signature.callee.declaration.type = true →
            ∃ type, signature.callee.directContext.localType fvarId = some type ∧
              Direct.isObjectType type = true) :
    CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
      (signatureObjects signatures)
      (Source.closedCall (rt := CertiLean.Runtime.model primitives) P primitives.call
        Source.Model.enter Source.Model.leave) := by
  refine (callContractWith_closedCall (kind := CertiLean.Runtime.Payload.Constructor)
    declaration_eq primitive distinct ?_).imp (fun _ heap => heap.kindHeap)
      (fun _ heap => heap.cascadeHeap)
  intro name signature signature_eq R _ contract frame headroom state finalState result _ fact
    ownedBoxed fits bounded execution
  have done :=
    OwnedFlow.returns (primitives := { primitives with call := R })
      (context := signature.callee.directContext)
      (objectResult := Direct.isObjectType signature.callee.declaration.type)
      ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
      (contract.imp (fun _ heap => heap.kindHeap) fun _ heap => heap.cascadeHeap)
      (boxed name signature signature_eq R frame) (resultScalar name signature signature_eq)
      (objectTypes name signature signature_eq) (resultObject name signature signature_eq)
      (flows name signature signature_eq) .refl ⟨fact.1, fact.2.1, fact.2.2.cascadeHeap⟩
      ownedBoxed fits bounded execution
  exact ⟨done.1, done.2.1, done.2.2.1.kindHeap, done.2.2.2.1, done.2.2.2.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime
