/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredImage
import CertiLean.Simulation.Concrete.Heap.CoveredJoins
import CertiLean.Simulation.Concrete.Heap.JoinedRun

/-!
# Calls of callees whose bodies declare join points

`CoveredJoinsReady.countedClightCallReturn`: the top-level counted call
(`CountedClightCallReturn`) of every callee whose body is `CoveredJoinsReady`, under the structural
environment of the jumps at the root anchored at the parameters of the callee that are not void,
from the entries of the arguments at those parameters (`nonvoidEntries`). It is
`CountedClightCallReturn.entries_of_joinedRecursive` at the body simulation
`CoveredJoinsReady.countedReturnRecursive`, whose local `lean_obj_tag` is absent from the entry
locals that the function entry allocates (`objectTagLocalAbsent`). It holds for every program,
runtime, callee and covered body.

`CoveredModule.joinsCallReturn`: every closed call of a covered module (`CoveredModule`) of a
callee whose body is `CoveredJoinsReadyWith` at the covered fact of its owned parameters is a
`CountedClightCallReturn` of the generated function from the entries of the arguments at the
parameters that are not void, from a state at the ownership `Entry` of the arguments in the heap
scope. It is `countedClightCallReturn` at the call relation of the
module, which the body keeps (`CoveredJoinsReady.withCall`), and holds for every program, runtime
and covered module.

`CoveredModule.joinsReturning_of_imageArguments`: the same call on arguments placed by a heap
image (`ImageArguments`) from any initial memory, whose owned arguments share no object, is
matched by the call of the generated C function on the entries of the C arguments at the
parameters that are not void, at every call continuation, in a world that carries the
`HeapBoundary` of the source state of the image (claim level 1). It is
`joinsCallReturn` at the entry facts of the image (`ImageArguments.entry`), for every program,
runtime, covered module and image.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**The top-level counted call of a callee whose body is `CoveredJoinsReady` (claim level (1)), for
all programs.** At every runtime with the object-tag layer `layer` and the header premises of
`CoveredJoinsReady.countedReturnRecursive`, let `callee` be a callee whose body `callee.code` is
`CoveredJoinsReadyWith … resetCalls` from `headroom` to `finalHeadroom` at the fact `fact`
(`ready`), whose jumps have the structural environment `structural` at the root anchored at its
parameters that are not void and its body, and whose calls of the names of `signatures` are
`CoveredCallRuns` (`runs`) and, when its reset blocks may have call `let`s (`resetCalls = true`),
have the laws `ResetCallLaws` (`laws`), where the count 1 has room for `headroom` (`bounded`). When
`bindParams` binds the parameters of `callee.declaration` to `arguments` in the frame
`Source.Model.enter state`, giving a source state typed by the body's context that satisfies `fact`,
and the body runs from it to `result` in `bodyState`, the Clight function `callee.lowered.function`
has a `CountedClightCallReturn` from `headroom` to `finalHeadroom` from the entries of `arguments`
at the parameters that are not void (`nonvoidEntries`), from `state` to `Source.Model.leave state
bodyState` with `result`, of the generated type `callee.declaration.type`:
`entries_of_joinedRecursive` at `countedReturnRecursive`, where the entry locals that the function
entry allocates have no `lean_obj_tag` local (`objectTagLocalAbsent` of `callee.functionNames`).
-/
theorem CoveredJoinsReady.countedClightCallReturn
    (callee : JoinedCallee program runtime)
    {ids : DataRuntimeHeaderClight.Identifiers}
    {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime callee.declaration callee.directContext callee.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection primitives signatures)
    {resetCalls : Bool}
    (laws :
      resetCalls = true →
        ResetCallLaws program runtime ids.release.projection primitives signatures)
    (layer : ObjectTagLayer program runtime)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection callee.directContext
        callee.lowered .stop
        (some ⟨(callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          callee.code⟩))
    (ready :
      CoveredJoinsReadyWith certified program runtime ids.release.projection primitives
        callee.directContext callee.declaration.type callee.lowered.function signatures frame
        finalHeadroom resetCalls headroom fact callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound : bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution : Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
      (.returned result bodyState)) :
    CountedClightCallReturn program runtime ids.release.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallReturn.entries_of_joinedRecursive callee
    (fun _ allocated _ _ _ _ tailed =>
      CoveredJoinsReady.countedReturnRecursive projection_eq certificate composites_eq includes
        decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
        incrementHeader decrementHeader callee.functionNames compatibility argumentsEnvironment
        header constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
        runs laws layer
        (callee.functionNames.objectTagLocalAbsent allocated
          (GeneratedMain.InlineHeaderClight.objectTagIdentifiers layer.ids) layer.identifier)
        structural ready bounded tailed)
    bound typed entryFact execution

/-- The facts of a tagged box hold at the primitives `{primitives with call := call}` for every call
relation `call`: none of them reads the call relation (the boxing refinement reads the boxes, the
unboxes and the byte order), for every runtime, runtime header and primitives. -/
def TaggedBoxFacts.withCall {runtimeHeader : Program.HeaderBoundary}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (facts : TaggedBoxFacts runtime runtimeHeader primitives) :
    TaggedBoxFacts runtime runtimeHeader { primitives with call := call } :=
  { includes := facts.includes, header := facts.header
    boxing := ⟨facts.boxing.box, facts.boxing.unbox⟩ }

/-- The held steps before the reuse switch of a reset block (`ResetHeldReady`) stay ready for every
call relation `call` of the primitives: only the tagged box step reads the primitives, through
`TaggedBoxFacts.withCall`, for every program, runtime, context, caller, signatures, token, flag,
masked locals, reuse switch, counted and owned locals, code and cost. -/
theorem ResetHeldReady.withCall {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked : List FVarId} {inner : Code .impure}
    {known held held' : List FVarId} {code : Code .impure} {cost : Nat}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (steps :
      ResetHeldReady certified program runtime primitives directContext caller signatures token
        flag masked inner known held code held' cost) :
    ResetHeldReady certified program runtime { primitives with call := call } directContext caller
      signatures token flag masked inner known held code held' cost := by
  induction steps with
  | done => exact .done
  | call callLet signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
      fresh resultBoxed notTail tokenFresh flagFresh maskedFresh _ ih =>
      exact .call callLet signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds
        reorder fresh resultBoxed notTail tokenFresh flagFresh maskedFresh ih
  | boxedScalar valueShape fit objectType fresh tokenFresh flagFresh maskedFresh _ ih =>
      exact .boxedScalar valueShape fit objectType fresh tokenFresh flagFresh maskedFresh ih
  | dec reorder _ ih => exact .dec reorder ih
  | inc member small _ ih => exact .inc member small ih
  | projectionInc valueShape objectType member fresh tokenFresh flagFresh maskedFresh small _ ih =>
      exact .projectionInc valueShape objectType member fresh tokenFresh flagFresh maskedFresh small
        ih
  | scalarLiteral valueShape isScalar fresh tokenFresh flagFresh maskedFresh _ ih =>
      exact .scalarLiteral valueShape isScalar fresh tokenFresh flagFresh maskedFresh ih
  | scalarSet member counted offsetFit aligned _ ih =>
      exact .scalarSet member counted offsetFit aligned ih
  | usizeSet member counted indexFit _ ih => exact .usizeSet member counted indexFit ih
  | constructor valueShape arguments_eq reference objectTypes reorder fresh tokenFresh flagFresh
      maskedFresh _ ih =>
      exact .constructor valueShape arguments_eq reference objectTypes reorder fresh tokenFresh
        flagFresh maskedFresh ih
  | natural valueShape range objectType literalHeader fresh tokenFresh flagFresh maskedFresh _ ih =>
      exact .natural valueShape range objectType literalHeader fresh tokenFresh flagFresh
        maskedFresh ih
  | taggedBox facts valueShape tagged fresh tokenFresh flagFresh maskedFresh _ ih =>
      exact .taggedBox (facts.withCall call) valueShape tagged fresh tokenFresh flagFresh
        maskedFresh ih

/-- Replace the primitive call relation in a decision if both leaf proofs transfer. -/
theorem ResetDecisionReady.withCall {directContext : Direct.Context} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {token flag : FVarId} {masked known held : List FVarId} {room : Nat} {code : Code .impure}
    {reuse covered reuse' covered' : List FVarId → Nat → Code .impure → Prop}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (reuseMap : ∀ {live budget tail}, reuse live budget tail → reuse' live budget tail)
    (coveredMap : ∀ {live budget tail}, covered live budget tail → covered' live budget tail)
    (tree : ResetDecisionReady certified program runtime primitives directContext caller signatures
      token flag masked reuse covered known held room code) :
    ResetDecisionReady certified program runtime { primitives with call := call } directContext
      caller signatures token flag masked reuse' covered' known held room code := by
  induction tree with
  | reuseLeaf leaf => exact .reuseLeaf (reuseMap leaf)
  | deleteLeaf leaf => exact .deleteLeaf (coveredMap leaf)
  | byteCases byte route _ ih => exact .byteCases byte route ih
  | steps prefixSteps _ ih => exact .steps (prefixSteps.withCall call) ih

/-- A chain of nested reset blocks (`NestedResetReady`) stays ready for every call relation `call`
of the primitives: the held steps of its innermost block stay ready (`ResetHeldReady.withCall`),
for every program, runtime, context, caller, headroom, locals, fact, code and join environments. -/
theorem NestedResetReady.withCall {directContext : Direct.Context} {caller : Clight.Function}
    {headroom : Nat} {outerToken outerFlag origin : FVarId}
    {outerMasked guarded masked owned bodyHeld : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {pre : CertiLean.Runtime.State → Prop} {block body : Code .impure}
    {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      NestedResetReady certified program runtime primitives directContext caller headroom
        outerToken outerFlag outerMasked guarded origin released masked indices owned pre block
        bodyJoins bodyHeadroom bodyHeld body) :
    NestedResetReady certified program runtime { primitives with call := call } directContext
      caller headroom outerToken outerFlag outerMasked guarded origin released masked indices
      owned pre block bodyJoins bodyHeadroom bodyHeld body := by
  induction ready with
  | held switch params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct outerFresh guardedFresh steps reuseSwitch
      reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
      slowReorder allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh
      guardedReuseFresh ownedAllocFresh restKept =>
      exact .held switch params typed declarationType discriminantType releasedFresh
        checkReleased checkFresh tokenFresh flagFresh distinct outerFresh guardedFresh
        (steps.withCall call) reuseSwitch reuseTarget reuseParams flagType reference
        fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
        fastReorder zFresh reuseFresh guardedReuseFresh ownedAllocFresh restKept
  | holder switch params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct outerFresh guardedFresh bodyValue reads
      scalarAllowed nonempty positions readsFresh innerPreWrite innerPreErasure holderReorder
      reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder
      allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh guardedReuseFresh
      ownedAllocFresh restKept _ ih =>
      exact .holder switch params typed declarationType discriminantType releasedFresh
        checkReleased checkFresh tokenFresh flagFresh distinct outerFresh guardedFresh bodyValue
        reads scalarAllowed nonempty positions readsFresh innerPreWrite innerPreErasure
        holderReorder reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
        consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
        reuseFresh guardedReuseFresh ownedAllocFresh restKept ih

/-- A `CoveredJoinsReadyWith` body stays ready for every call relation `call` of the primitives: the
selection of an arm reads the tag of a value and a literal `let` reads the literal step, neither of
which depends on `call`, for every program, runtime, frame, headroom and fact. -/
theorem CoveredJoinsReady.withCall
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code) :
    CoveredJoinsReadyWith certified program runtime projectionIds { primitives with call := call }
      directContext returnType caller signatures frame finalHeadroom resetCalls headroom fact
      code := by
  induction ready with
  | cases ready joinPoints implies => exact .cases (ready.withCall call) joinPoints implies
  | objectCases lookup objectType shape route _ ih =>
      exact .objectCases lookup objectType shape route ih
  | projection valueShape objectType factWrite _ ih =>
      exact .projection valueShape objectType factWrite ih
  | resetReuse switch value chain literals params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry _ ih =>
      exact .resetReuse switch value chain literals params typed declarationType discriminantType
        releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch
        reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes slowReorder
        allocFresh keptPairs storedPositions fastReorder zFresh entry ih
  | resetReuseCalls allowed switch value chain literals calls bodyLiterals namesFresh params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh
      distinct reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry _
      ih =>
      exact .resetReuseCalls allowed switch value chain literals calls bodyLiterals namesFresh
        params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh entry ih
  | resetReuseHeld allowed switch value chain literals steps literalRefinement params typed
      declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh
      distinct reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry
      stores storesJoins _ ih =>
      exact .resetReuseHeld allowed switch value chain literals (steps.withCall call)
        literalRefinement
        params typed declarationType discriminantType releasedFresh checkReleased checkFresh
        tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh entry stores storesJoins ih
  | resetDecision allowed deleteHeader literalRefinement switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct entry
      tree =>
      refine CoveredJoinsReadyWith.resetDecision (primitives := { primitives with call := call })
        allowed deleteHeader literalRefinement switch params
        typed declarationType discriminantType releasedFresh checkReleased checkFresh tokenFresh
        flagFresh distinct entry ?_
      refine tree.withCall call ?_ ?_
      · intro live budget code leaf
        cases leaf with
        | join switch target params byte reference fits args types slow allocFresh kept positions fast
            fresh ready =>
            exact .join switch target params byte reference fits args types slow allocFresh kept
              positions fast fresh ⟨ready.1, ready.2.withCall call⟩
      · exact fun leaf => ⟨leaf.1, leaf.2.withCall call⟩
  | increment allowed small transport _ ih => exact .increment allowed small transport ih
  | decrement allowed live transport _ ih => exact .decrement allowed live transport ih
  | decrementKnown allowed fit live transport _ ih =>
      exact .decrementKnown allowed fit live transport ih
  | resetNested allowed switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct guardedFresh value readValue readType
      member sized positions reorder sub readFresh readTokenFresh readFlagFresh innerSwitch
      innerMasked innerParams innerTyped innerDeclarationType innerDiscriminantType
      innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
      innerDistinct outerFresh innerValue innerReuseSwitch innerReuseTarget innerReuseParams
      innerFlagType innerReference innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder
      innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder innerZFresh
      innerReuseFresh innerOwnedAllocFresh innerRestKept innerReuseValue reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
      keptPairs storedPositions fastReorder zFresh entry _ ih =>
      exact .resetNested allowed switch params typed declarationType discriminantType releasedFresh
        checkReleased checkFresh tokenFresh flagFresh distinct guardedFresh value readValue readType
        member sized positions reorder sub readFresh readTokenFresh readFlagFresh innerSwitch
        innerMasked innerParams innerTyped innerDeclarationType innerDiscriminantType
        innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
        innerDistinct outerFresh innerValue innerReuseSwitch innerReuseTarget innerReuseParams
        innerFlagType innerReference innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder
        innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder innerZFresh
        innerReuseFresh innerOwnedAllocFresh innerRestKept innerReuseValue reuseSwitch reuseTarget
        reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
        keptPairs storedPositions fastReorder zFresh entry ih
  | scalarCases allowed discriminantType route _ ih =>
      exact .scalarCases allowed discriminantType route ih
  | resetArms allowed switch value keepValue keepParams deleteParams joinsDistinct armsReady
      deleteHeader chain literals steps literalRefinement params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
      reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
      slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry stores storesJoins
      _ _ ih deleteIh =>
      exact .resetArms allowed switch value keepValue keepParams deleteParams joinsDistinct
        armsReady deleteHeader chain literals (steps.withCall call) literalRefinement params typed
        declarationType
        discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
        reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
        slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry stores
        storesJoins ih deleteIh
  | resetReuseNestedHeld allowed switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams
      flagType reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
      storedPositions fastReorder zFresh value reads nonempty positions readsFresh holderReorder
      innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
      innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
      innerDistinct outerFresh innerPre innerReuseSwitch innerReuseTarget innerReuseParams
      innerFlagType innerReference innerFits innerConsumedArgs innerConsumedTypes
      innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder
      innerZFresh reuseFresh ownedAllocFresh restKept innerSteps literalRefinement entry _ ih =>
      exact .resetReuseNestedHeld allowed switch params typed declarationType discriminantType
        releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
        reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
        keptPairs storedPositions fastReorder zFresh value reads nonempty positions readsFresh
        holderReorder innerSwitch innerParams innerTyped innerDeclarationType
        innerDiscriminantType innerReleasedFresh innerCheckReleased innerCheckFresh
        innerTokenFresh innerFlagFresh innerDistinct outerFresh (innerPre.withCall call)
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference innerFits
        innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs
        innerStoredPositions innerFastReorder innerZFresh reuseFresh ownedAllocFresh restKept
        (innerSteps.withCall call) literalRefinement entry ih
  | resetReuseNestedChain allowed switch params typed declarationType discriminantType
      releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty
      positions readsFresh innerPreWrite innerPreErasure holderReorder inner literalRefinement
      reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
      slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry _ ih =>
      exact .resetReuseNestedChain allowed switch params typed declarationType discriminantType
        releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty
        positions readsFresh innerPreWrite innerPreErasure holderReorder (inner.withCall call)
        literalRefinement reuseSwitch reuseTarget reuseParams flagType reference fits
        consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
        zFresh entry ih

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**A closed call of a body whose object `cases` arms may declare reset blocks, over a covered module,
for all programs.** Let `P` be a covered module over `primitives` with signatures `signatures`
(`CoveredModule`) and `top` a callee whose body may declare join points (`JoinedCallee`), whose
declaration is every declaration of `P` with its name (`unique`), which no primitive call answers
(`notPrimitive`), whose jumps have the structural environment `structural` at the root anchored at
its parameters that are not void and its body, and whose body is `CoveredJoinsReadyWith …
resetCalls` with the calls of `signatures` at the covered fact of its owned parameters and `extra`,
at every frame and headroom (`ready`), at every runtime with the object-tag layer `layer` and the
header premises of `CoveredJoinsReady.countedReturnRecursive`, where, when its reset blocks may have
call `let`s (`resetCalls = true`), the closed calls of `P` have the image laws at level 3 over
themselves (`images`) and the frame law (`around`). Then every closed call of `P` of the name of
`top` on arguments of the parameter types (`typed`), from a state at `Entry` for the owned arguments
and a frame, in the heap scope, where binding the arguments gives a state of `extra` (`entryExtra`),
is a `CountedClightCallReturn` of the generated function of `top` from `headroom + cost` to
`headroom` from the entries of the arguments at the parameters that are not void
(`nonvoidEntries`), the arguments of the C function, at every headroom with
`1 + (headroom + cost) < 2 ^ 31`: as `CoveredModule.casesCallReturn`, with
`CoveredJoinsReady.withCall` and `CoveredJoinsReady.countedClightCallReturn`. From all the
arguments it is `CountedClightCallReturn.of_entries`.
-/
theorem CoveredModule.joinsCallReturn
    {P : List (Decl .impure)} {ids : DataRuntimeHeaderClight.Identifiers}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule ids.release.projection primitives P signatures)
    (top : JoinedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (layer : ObjectTagLayer program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop} {resetCalls : Bool}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredJoinsReadyWith certified program runtime ids.release.projection primitives
          top.directContext top.declaration.type top.lowered.function signatures frame headroom
          resetCalls (headroom + cost)
          (fun state =>
            CoveredFact frame
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (images :
      resetCalls = true →
        ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
          ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
              Source.Model.leave name values state finalState result →
            CertiLean.Runtime.CallImages
              (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave) 3 name values state finalState result)
    (around :
      resetCalls = true →
        CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
          (signatureObjects signatures)
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    (call :
      Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave top.declaration.name arguments state finalState result)
    (typed : ParametersTyped top.declaration.params.toList arguments)
    (entry :
      CertiLean.Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (top.declaration.params.toList.map (·.borrow))
          arguments ++ frame) state state)
    (scope :
      CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap)
    (entryExtra :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList arguments
            (Source.Model.enter state) = some entryState →
          extra entryState)
    (headroom : Nat) (bounded : 1 + (headroom + cost) < 2 ^ 31) :
    CountedClightCallReturn program runtime ids.release.projection top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom
      (nonvoidEntries top.declaration.params.toList arguments) state finalState result := by
  rcases Source.closedCall_cases call with primitive | ⟨d, inP, name_eq, body, value, entryState,
    bodyState, binding, execution, rfl⟩
  · exact absurd primitive (notPrimitive _ _ _ _)
  obtain rfl := unique d inP name_eq
  have code_eq : DeclValue.code body = .code top.code := value.symm.trans top.value
  injection code_eq with body_eq
  subst body_eq
  have bindingWithCall :
      bindParams
          (Runtime.model
            { primitives with
              call :=
                Source.closedCall (rt := Runtime.model primitives) P primitives.call
                  Source.Model.enter Source.Model.leave })
          top.declaration.params.toList arguments (Source.Model.enter state) =
        some entryState :=
    (Source.bindParams_withCall (rt := Runtime.model primitives)
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave) _ _ _).trans binding
  have directTarget : top.directContext.target = Surface.TargetModel.lp64 := by
    rw [top.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have directContext_eq :
      top.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := top.declaration.name
        currentParameters := top.declaration.params
      } := by
    rw [top.context_eq, baseContext_eq]
  exact CoveredJoinsReady.countedClightCallReturn top projection_eq certificate composites_eq
    includes
    (decrementRefinement_withCall decrementRefinement
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave))
    module.input_eq directTarget
    exclusive objectLayout namesNodup incrementHeader decrementHeader
    (programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl)
    argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader tagHeader
    setters littleEndian module.coveredCallRuns
    (fun allowed => ⟨_, module.coveredCallRuns, images allowed, around allowed⟩) layer
    structural (CoveredJoinsReady.withCall _ (ready frame headroom)) bounded bindingWithCall
    (SourceStateTyped.of_bindParams top.parameterTypes typed
      (SourceStateTyped.enter top.directContext state) bindingWithCall)
    ⟨CoveredFact.bindParams top.parametersNodup bindingWithCall entry scope,
      entryExtra entryState binding⟩
    execution

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A body whose object `cases` arms may declare reset blocks returns at the top level on placed
arguments (claim level 1, all programs).** For a covered module `P` and a callee `top` at the
premises of `CoveredModule.joinsCallReturn` (with its `images` and `around`), whose body is
`CoveredJoinsReadyWith … resetCalls` at the covered fact of its owned parameters and `extra`
(`ready`): for arguments placed by a heap image (`ImageArguments`) of the parameter types (`typed`),
where binding the source arguments in the source state of the image gives a state of `extra`
(`entryExtra`), whose owned arguments share no object with each other or with the object fields of
the image (`unshared`), whose entries at the parameters that are not void (`nonvoidEntries`) are
cast to the parameter types of the generated function (`casted`), and every headroom with
`1 + (headroom + cost) < 2 ^ 31`, some world carries the `HeapBoundary` of the source state of the
image in the placed memory, and every closed call of `P` of the name of `top` on the source
arguments is matched, at every call continuation, by the call of the generated function on those
entries: it steps to a state that returns a value related to the source result in a world
extending the first. As `CoveredModule.casesReturning_of_imageArguments`, with
`CoveredModule.joinsCallReturn` at `ImageArguments.entry` and
`CountedClightCallReturn.returning_of_presentImageArguments`.
-/
theorem CoveredModule.joinsReturning_of_imageArguments
    {P : List (Decl .impure)} {ids : DataRuntimeHeaderClight.Identifiers}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (module : CoveredModule ids.release.projection primitives P signatures)
    (top : JoinedCallee program runtime)
    (baseContext_eq : top.baseContext = resolved.context runtimeBoundary)
    (layer : ObjectTagLayer program runtime)
    (unique : ∀ d ∈ P, d.name = top.declaration.name → d = top.declaration)
    (notPrimitive :
      ∀ arguments state finalState result,
        ¬ primitives.call top.declaration.name arguments state finalState result)
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (exclusive :
      DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
        runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids))
    (objectLayout :
      program.composites ids.release.projection.objectComposite =
        some ids.release.projection.objectLayout)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (incrementHeader :
      OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (decrementHeader :
      OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
        runtimeHeader)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop} {resetCalls : Bool}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredJoinsReadyWith certified program runtime ids.release.projection primitives
          top.directContext top.declaration.type top.lowered.function signatures frame headroom
          resetCalls (headroom + cost)
          (fun state =>
            CoveredFact frame
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
    (images :
      resetCalls = true →
        ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
          ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
          Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
              Source.Model.leave name values state finalState result →
            CertiLean.Runtime.CallImages
              (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave) 3 name values state finalState result)
    (around :
      resetCalls = true →
        CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
          (signatureObjects signatures)
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave))
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (typed : ParametersTyped top.declaration.params.toList inputs.sources)
    (entryExtra :
      ∀ entryState,
        bindParams (Runtime.model primitives) top.declaration.params.toList inputs.sources
            (Source.Model.enter inputs.image.source) = some entryState →
          extra entryState)
    (unshared :
      ImageUnshared inputs.image
        (CertiLean.Runtime.ownedArguments
          (top.declaration.params.toList.map (·.borrow)) inputs.values))
    (casted :
      ArgumentsCasted program runtime (inputs.image.target initialMemory).1
        (top.lowered.function.parameters.map Prod.snd)
        (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))) :
    ∃ allocation,
      HeapBoundary ids.release.projection (LocalBlock HeapImage.noLocals) (fun _ => none)
          (headroom + cost) allocation inputs.image.source
          (inputs.image.target initialMemory).1 ∧
        ∀ {finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value},
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave top.declaration.name inputs.sources
              inputs.image.source finalState result →
          ∀ {continuation : ClightSemantics.Continuation (clightModel program runtime)},
            continuation.IsCall →
            ∃ resultValue finalMemory finalAllocation traces,
              ClightSemantics.Steps (clightModel program runtime)
                  (Clight1FunctionEntry program runtime)
                  (.calling (.internal top.lowered.function)
                    (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))
                    continuation (inputs.image.target initialMemory).1)
                  traces
                  (.returning resultValue continuation.callContinuation finalMemory) ∧
                allocation.Extends finalAllocation ∧
                finalAllocation.ValueRelation result resultValue :=
  CountedClightCallReturn.returning_of_presentImageArguments (·.type.isVoid)
    top.declaration.params.toList inputs initialMemory room
    (fun call => module.joinsCallReturn (frame := []) top baseContext_eq layer unique notPrimitive
        projection_eq certificate composites_eq includes decrementRefinement exclusive
        objectLayout namesNodup incrementHeader decrementHeader argumentsEnvironment header
        constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
        structural ready images around call typed
        (by rw [List.append_nil]; exact inputs.entry unshared)
        ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
        entryExtra headroom room) casted

end CertiLean.CompCert.V318.Concrete.Runtime
