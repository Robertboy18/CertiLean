/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Scalar.ShapedCall
public import CertiLean.Simulation.Concrete.Heap.Covered.JoinsCall
public import CertiLean.Simulation.Concrete.Heap.Covered.ReadImage
public import CertiLean.Simulation.Concrete.Heap.Covered.ScalarJoins
public import CertiLean.Simulation.Concrete.Heap.JoinedRunAt

/-!
# Calls of callees whose bodies read scalar fields before a covered body with join points

`CoveredScalarJoinsReady.countedClightCallReturnAt`: the top-level counted call
(`CountedClightCallReturnAt`) of every callee whose body is `CoveredScalarJoinsReady`, scalar field
reads before a body that is ready for the covered route, from every caller world in whose memory
the scalar areas of the source heap's objects are in place (`ScalarHeapReady`), from the entries
of the arguments at the parameters that are not void (`nonvoidEntries`), the arguments of the C
function, at a jump environment anchored at those parameters. It is
`CountedClightCallReturnAt.entries_of_joinedRecursiveWith` at the further entry premise
`ScalarHeapReady`
and the body simulation `CoveredScalarJoinsReadyWith.countedReturnRecursiveWith`; the caller's
`ScalarHeapReady` reaches the callee's entry (`ScalarHeapReady.of_bindParams`). It holds for every
program, runtime, callee and such body.

`CoveredScalarJoinsReady.withCall`: such a body stays ready for every call relation of the
primitives, since a scalar field read evaluates without a call.
`CoveredModule.scalarJoinsCallReturn`: every closed call of a covered module of such a callee is
that counted call, as `CoveredModule.joinsCallReturn` is for a covered joins body.
`CoveredModule.scalarJoinsReturning_of_imageArguments`: on arguments placed by a heap image, such
a call returns at the top level from the world of the image, whose memory has `ScalarHeapReady`
(`HeapBoundary.of_imageArguments`), as the call of the generated function on the entries of the C
arguments at the parameters that are not void.

`CoveredScalarJoinsReadyWith.withCall`, `CoveredScalarJoinsReadyWith.countedClightCallReturnAt`,
`CoveredModule.scalarJoinsCallReturnWith`,
`CoveredModule.scalarJoinsReturning_of_imageArgumentsWith`: the same for a body that is
`CoveredScalarJoinsReadyWith … resetCalls`, whose reset blocks may hold calls when
`resetCalls = true`, at the laws `ResetCallLaws` (or the image laws and the frame law of the closed
calls of the module, as in `CoveredModule.joinsCallReturn`); the theorems above are their case
`resetCalls = false`.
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

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}

/-- `CoveredScalarJoinsReadyWith` at another call relation `call` of the primitives, at every
`resetCalls`: a scalar field read and a scalar unbox evaluate without a call, so their evaluation
under `call` is one under the primitives' calls, and the boxing refinement does not depend on the
calls; an object field read and an increment do not depend on the primitives; a chain of nested
reset blocks is `NestedResetReadyWith.withCall`; and the covered body after the reads is
`CoveredJoinsReady.withCall`. -/
theorem CoveredScalarJoinsReadyWith.withCall
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code) :
    CoveredScalarJoinsReadyWith certified program runtime projectionIds
      { primitives with call := call } directContext returnType caller signatures frame
      finalHeadroom resetCalls headroom fact code := by
  induction ready with
  | joins ready => exact .joins (CoveredJoinsReady.withCall call ready)
  | scalarProjection valueShape typed aligned fit factWrite _ ih =>
      refine .scalarProjection valueShape typed aligned fit (fun held evaluated => ?_) ih
      refine factWrite held ?_
      rw [valueShape] at evaluated ⊢
      match evaluated with
      | .scalarProjection object projected => exact .scalarProjection object projected
  | projection valueShape objectType factWrite _ ih =>
      exact .projection valueShape objectType factWrite ih
  | scalarCases allowed discriminantType route _ ih =>
      exact .scalarCases allowed discriminantType route ih
  | unbox valueShape scalar boxing factWrite _ ih =>
      refine .unbox valueShape scalar ⟨boxing.box, boxing.unbox⟩ (fun held evaluated => ?_) ih
      refine factWrite held ?_
      rw [valueShape] at evaluated ⊢
      match evaluated with
      | .unbox read unboxed => exact .unbox read unboxed
  | resetHolderLiterals allowed switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget reuseParams
      flagType reference fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
      storedPositions fastReorder zFresh value reads nonempty positions readsFresh holderReorder
      innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
      innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
      innerDistinct outerFresh innerValue innerLiterals innerReadyLets innerReuseSwitch
      innerReuseTarget innerReuseParams innerFlagType innerReference innerFits innerConsumedArgs
      innerConsumedTypes
      innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder
      innerZFresh reuseFresh ownedAllocFresh restKept innerSteps literalRefinement entry
      stores storesJoins bodyReady =>
      exact .resetHolderLiterals allowed switch params typed declarationType discriminantType
        releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct reuseSwitch reuseTarget
        reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
        keptPairs storedPositions fastReorder zFresh value reads nonempty positions readsFresh
        holderReorder innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
        innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
        innerDistinct outerFresh innerValue innerLiterals innerReadyLets innerReuseSwitch
        innerReuseTarget innerReuseParams innerFlagType innerReference innerFits innerConsumedArgs
        innerConsumedTypes
        innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder
        innerZFresh reuseFresh ownedAllocFresh restKept (innerSteps.withCall call)
        literalRefinement entry stores storesJoins (CoveredJoinsReady.withCall call bodyReady)
  | resetNestedChain allowed switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty positions
      readsFresh innerPreWrite innerPreErasure holderReorder inner literalRefinement reuseSwitch
      reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes slowReorder
      allocFresh keptPairs storedPositions fastReorder zFresh entry bodyReady =>
      exact .resetNestedChain allowed switch params typed declarationType discriminantType
        releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty
        positions readsFresh innerPreWrite innerPreErasure holderReorder
        (NestedResetReadyWith.withCall call inner) literalRefinement reuseSwitch reuseTarget
        reuseParams flagType reference fits consumedArgs consumedTypes slowReorder allocFresh
        keptPairs storedPositions fastReorder zFresh entry
        (CoveredJoinsReady.withCall call bodyReady)
  | increment allowed small transport _ ih => exact .increment allowed small transport ih

/-- `CoveredScalarJoinsReady` at another call relation `call` of the primitives: a scalar field
read evaluates without a call, so its evaluation under `call` is one under the primitives' calls;
an object field read does not depend on the primitives; and the covered body after the reads is
`CoveredJoinsReady.withCall`: `CoveredScalarJoinsReadyWith.withCall` at `resetCalls = false`. -/
theorem CoveredScalarJoinsReady.withCall
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact code) :
    CoveredScalarJoinsReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType caller signatures frame finalHeadroom headroom fact code :=
  CoveredScalarJoinsReady.ofWith (CoveredScalarJoinsReadyWith.withCall call ready.toWith)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
The runtime and header facts that the covered claims of a body with scalar field reads take beside
the conjunctions `lets` and `constructors` of `CoveredModule.scalarJoinsReturning_of_checked`: the
reference-count layer of the runtime, the header certificates of the increment, decrement and
tag-set functions, the exclusivity certificate of the data identifiers `ids`, the object layout of
their projection identifiers, distinct definition names and the scalar getters of the program.
-/
structure CoveredScalarRuntimeFacts (program : CheckedProgram) (runtime : Runtime.Interface)
    (runtimeHeader : Program.HeaderBoundary) (ids : DataRuntimeHeaderClight.Identifiers) where
  /-- The reference-count layer of the runtime. -/
  includes : RefCountRuntimeLayer.Includes runtime
  /-- The header certificate of the increment functions. -/
  incrementHeader :
    OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader
  /-- The header certificate of the decrement functions. -/
  decrementHeader :
    OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
      runtimeHeader
  /-- The exclusivity certificate of the data identifiers. -/
  exclusive :
    DataRuntimeHeaderClight.ExclusiveBoundaryCertificate LP64ClightContext.context
      runtimeHeader (DataRuntimeHeaderClight.exclusiveIdentifiers ids)
  /-- The object composite of the projection identifiers has the object layout. -/
  objectLayout :
    program.composites ids.release.projection.objectComposite =
      some ids.release.projection.objectLayout
  /-- The definition names of the program are distinct. -/
  namesNodup : (program.input.definitions.map Prod.fst).Nodup
  /-- The header certificate of `lean_ctor_set_tag`. -/
  tagHeader :
    SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader
  /-- The scalar getters of the header in the program. -/
  getters : GetterMembers program

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
`CoveredScalarRuntimeFacts` with the facts of the generated header that
`CoveredModule.scalarJoinsReturning_of_checked` takes in its conjunctions `lets` and
`constructors`: the projection identifiers of `ids` are the generated-main ones, the emitted
program certificate and its composites, the box header certificate, the constructor and scalar
setter layers of the runtime, the object set header certificate and the scalar setters.
-/
structure CoveredScalarHeaderFacts (program : CheckedProgram) (runtime : Runtime.Interface)
    (runtimeHeader : Program.HeaderBoundary) (ids : DataRuntimeHeaderClight.Identifiers)
    extends CoveredScalarRuntimeFacts program runtime runtimeHeader ids where
  /-- The projection identifiers of `ids` are the generated-main ones. -/
  projection_eq :
    ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection
  /-- The emitted program certificate. -/
  certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program
  /-- The composites of the program are the generated-main layout's. -/
  composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites
  /-- The header certificate of the box functions. -/
  header :
    Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader
  /-- The constructor layer of the runtime. -/
  constructorIncludes :
    ConstructorRuntimeLayer.Includes runtime program ids.release.projection
  /-- The scalar setter layer of the runtime. -/
  setterIncludes : ScalarSetRuntimeLayer.Includes runtime program
  /-- The header certificate of `lean_ctor_set`. -/
  objectSetHeader :
    Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader
  /-- The scalar setters of the header in the program. -/
  setters : ScalarSetters program runtimeHeader

/--
The laws of the closed calls of a module `P` that a reset block with calls needs, when reset
blocks may hold calls (`resetCalls = true`): the image laws with total correctness over the closed calls
themselves (`images`) and the frame law of the counted signatures `signatures` (`around`), as the
premises `images` and `around` of `CoveredModule.joinsCallReturn`.
-/
structure CoveredScalarCallLaws (primitives : Runtime.Primitives) (resetCalls : Bool)
    (P : List (Decl .impure))
    (signatures : Name → Option (CountedSignature certified program runtime)) : Prop where
  /-- The image laws with total correctness of the closed calls of `P`. -/
  images :
    resetCalls = true →
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
            Source.Model.leave name values state finalState result →
          CertiLean.Runtime.CallImages
            (Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave) 3 name values state finalState result
  /-- The frame law of the closed calls of `P` at the counted signatures. -/
  around :
    resetCalls = true →
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures)
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call
          Source.Model.enter Source.Model.leave)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**The top-level counted call of a callee whose body reads scalar fields before a covered body whose
reset blocks may hold calls (compiler IR → C refinement), for all programs.** As
`CoveredScalarJoinsReady.countedClightCallReturnAt`, with its header premises in `headerFacts`, for
a callee whose body `callee.code` is `CoveredScalarJoinsReadyWith … resetCalls` (`ready`), where,
when its reset blocks may hold call `let`s, boxed scalar `let`s and releases (`resetCalls = true`),
the calls of the names of `signatures` have the laws `ResetCallLaws` (`laws`): the counted call
`CountedClightCallReturnAt` from `headroom` to `finalHeadroom` from the entries of `arguments` at
the parameters that are not void (`nonvoidEntries`), from every caller world whose memory has
`ScalarHeapReady` at `state`, by `CountedClightCallReturnAt.entries_of_joinedRecursiveWith` and
`CoveredScalarJoinsReadyWith.countedReturnRecursiveWith`.
-/
theorem CoveredScalarJoinsReadyWith.countedClightCallReturnAt
    (callee : JoinedCallee program runtime)
    {ids : DataRuntimeHeaderClight.Identifiers}
    {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop}
    (headerFacts : CoveredScalarHeaderFacts program runtime runtimeHeader ids)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : callee.directContext.target = Surface.TargetModel.lp64)
    (compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime callee.declaration callee.directContext callee.lowered.function)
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
      CoveredScalarJoinsReadyWith certified program runtime ids.release.projection primitives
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
    CountedClightCallReturnAt (fun _ allocation memory => ScalarHeapReady allocation state memory)
      program runtime ids.release.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  CountedClightCallReturnAt.entries_of_joinedRecursiveWith callee (extras := [ScalarHeapReady])
    (fun _ _ _ _ _ allocated _ _ _ tailed =>
      CoveredScalarJoinsReadyWith.countedReturnRecursiveWith headerFacts.projection_eq
        headerFacts.certificate headerFacts.composites_eq headerFacts.getters headerFacts.includes
        decrementRefinement checkedProgramInput directTarget headerFacts.exclusive
        headerFacts.objectLayout headerFacts.namesNodup headerFacts.incrementHeader
        headerFacts.decrementHeader callee.functionNames compatibility argumentsEnvironment
        headerFacts.header headerFacts.constructorIncludes headerFacts.setterIncludes
        headerFacts.objectSetHeader headerFacts.tagHeader headerFacts.setters littleEndian runs laws
        layer
        (callee.functionNames.objectTagLocalAbsent allocated
          (GeneratedMain.InlineHeaderClight.objectTagIdentifiers layer.ids) layer.identifier)
        structural ready bounded tailed)
    (fun _ _ _ _ _ scalarHeap relation extension preservation _ member => by
      rcases List.mem_singleton.mp member with rfl
      exact ScalarHeapReady.of_bindParams scalarHeap relation bound extension preservation)
    bound typed entryFact execution

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**The top-level counted call of a callee whose body reads scalar fields before a covered body
(compiler IR → C refinement), for all programs.** At every runtime with the object-tag layer `layer`, the
scalar getters `getters` and the header premises of `CoveredJoinsReady.countedClightCallReturn`,
let `callee` be a callee whose body `callee.code` is `CoveredScalarJoinsReady` from `headroom` to
`finalHeadroom` at the fact `fact` (`ready`), whose jumps have the structural environment
`structural` at the root anchored at its parameters that are not void and its body, and whose calls
of the names of `signatures` are `CoveredCallRuns` (`runs`), where the count 1 has room for
`headroom` (`bounded`). When `bindParams` binds the parameters of `callee.declaration` to
`arguments` in the frame `Source.Model.enter state`, giving a source state typed by the body's
context that satisfies `fact`, and the body runs from it to `result` in `bodyState`, the Clight
function `callee.lowered.function` has a `CountedClightCallReturnAt` from `headroom` to
`finalHeadroom` from the entries of `arguments` at the parameters that are not void
(`nonvoidEntries`), from `state` to `Source.Model.leave state bodyState` with `result`, of the
generated type `callee.declaration.type`, from every caller world whose memory has
`ScalarHeapReady` at `state`: `CountedClightCallReturnAt.entries_of_joinedRecursiveWith` at
`extras := [ScalarHeapReady]` and
`CoveredScalarJoinsReadyWith.countedReturnRecursiveWith`, where the entry locals that the function
entry allocates have no `lean_obj_tag` local (`objectTagLocalAbsent` of `callee.functionNames`).
-/
theorem CoveredScalarJoinsReady.countedClightCallReturnAt
    (callee : JoinedCallee program runtime)
    {ids : DataRuntimeHeaderClight.Identifiers}
    {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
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
    (layer : ObjectTagLayer program runtime)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection callee.directContext
        callee.lowered .stop
        (some ⟨(callee.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          callee.code⟩))
    (ready :
      CoveredScalarJoinsReady certified program runtime ids.release.projection primitives
        callee.directContext callee.declaration.type callee.lowered.function signatures frame
        finalHeadroom headroom fact callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (bound : bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
      (Source.Model.enter state) = some entryState)
    (typed : SourceStateTyped callee.directContext entryState)
    (entryFact : fact entryState)
    (execution : Exec (Runtime.model primitives) JoinEnv.empty entryState callee.code
      (.returned result bodyState)) :
    CountedClightCallReturnAt (fun _ allocation memory => ScalarHeapReady allocation state memory)
      program runtime ids.release.projection callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom
      (nonvoidEntries callee.declaration.params.toList arguments) state
      (Source.Model.leave state bodyState) result :=
  CoveredScalarJoinsReadyWith.countedClightCallReturnAt (resetCalls := false) callee
    ⟨⟨includes, incrementHeader, decrementHeader, exclusive, objectLayout, namesNodup, tagHeader,
      getters⟩, projection_eq, certificate, composites_eq, header, constructorIncludes,
      setterIncludes, objectSetHeader, setters⟩
    decrementRefinement checkedProgramInput directTarget compatibility argumentsEnvironment
    littleEndian runs (fun no => nomatch no) layer structural ready.toWith bounded bound typed
    entryFact execution

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**A closed call of a body with scalar field reads before a covered body whose reset blocks may hold
calls, over a covered module, for all programs.** As `CoveredModule.scalarJoinsCallReturn`, for a
callee `top` whose body is `CoveredScalarJoinsReadyWith … resetCalls` at the covered fact of its
owned parameters and `extra`, at every frame and headroom (`ready`), where, when its reset blocks
may hold calls (`resetCalls = true`), the closed calls of `P` have the image laws with total correctness over
themselves and the frame law, as in `CoveredModule.joinsCallReturn` (`callLaws`), and with the
header premises of `CoveredModule.scalarJoinsCallReturn` in `headerFacts`: every closed call of `P`
of the name of `top` at those premises is a `CountedClightCallReturnAt` of the generated function of
`top` from `headroom + cost` to `headroom` from the entries of the arguments at the parameters that
are not void (`nonvoidEntries`), from every caller world whose memory has `ScalarHeapReady` at the
caller state, with `CoveredScalarJoinsReadyWith.withCall` and
`CoveredScalarJoinsReadyWith.countedClightCallReturnAt`.
-/
theorem CoveredModule.scalarJoinsCallReturnWith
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
    (headerFacts : CoveredScalarHeaderFacts program runtime runtimeHeader ids)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop} {resetCalls : Bool}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredScalarJoinsReadyWith certified program runtime ids.release.projection primitives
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
    (callLaws : CoveredScalarCallLaws primitives resetCalls P signatures)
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
    CountedClightCallReturnAt (fun _ allocation memory => ScalarHeapReady allocation state memory)
      program runtime ids.release.projection top.lowered.function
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
  exact CoveredScalarJoinsReadyWith.countedClightCallReturnAt top headerFacts
    (decrementRefinement_withCall decrementRefinement
      (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
        Source.Model.leave))
    module.input_eq directTarget
    (programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl)
    argumentsEnvironment littleEndian module.coveredCallRuns
    (fun allowed =>
      ⟨_, module.coveredCallRuns, callLaws.images allowed, callLaws.around allowed⟩)
    layer
    structural (CoveredScalarJoinsReadyWith.withCall _ (ready frame headroom)) bounded
    bindingWithCall
    (SourceStateTyped.of_bindParams top.parameterTypes typed
      (SourceStateTyped.enter top.directContext state) bindingWithCall)
    ⟨CoveredFact.bindParams top.parametersNodup bindingWithCall entry scope,
      entryExtra entryState binding⟩
    execution

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
/--
**A closed call of a body with scalar field reads before a covered body with join points, over a
covered module, for all programs.** Let `P` be a covered module over `primitives` with signatures
`signatures` (`CoveredModule`) and `top` a callee whose body may declare join points
(`JoinedCallee`), whose declaration is every declaration of `P` with its name (`unique`), which no
primitive call answers (`notPrimitive`), whose jumps have the structural environment `structural`
at its parameters that are not void, and whose body is `CoveredScalarJoinsReady` with the calls of
`signatures` at the covered fact of its owned parameters and `extra`, at every frame and headroom
(`ready`). Then every closed call of
`P` of the name of `top` on arguments of the parameter types (`typed`), from a state at `Entry`
for the owned arguments and a frame, in the heap scope, where binding the arguments gives a state
of `extra` (`entryExtra`), is a `CountedClightCallReturnAt` of the generated function of `top`
from `headroom + cost` to `headroom` from the entries of the arguments at the parameters that are
not void (`nonvoidEntries`), from every caller world whose memory has `ScalarHeapReady` at the
caller state, at every headroom with `1 + (headroom + cost) < 2 ^ 31`: as
`CoveredModule.joinsCallReturn`, with `CoveredScalarJoinsReady.withCall` and
`CoveredScalarJoinsReady.countedClightCallReturnAt`.
-/
theorem CoveredModule.scalarJoinsCallReturn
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
    (getters : GetterMembers program)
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
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredScalarJoinsReady certified program runtime ids.release.projection primitives
          top.directContext top.declaration.type top.lowered.function signatures frame headroom
          (headroom + cost)
          (fun state =>
            CoveredFact frame
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    {arguments frame : List CertiLean.Runtime.Value}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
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
    CountedClightCallReturnAt (fun _ allocation memory => ScalarHeapReady allocation state memory)
      program runtime ids.release.projection top.lowered.function
      (GeneratedValueType · top.declaration.type) (headroom + cost) headroom
      (nonvoidEntries top.declaration.params.toList arguments) state finalState result :=
  module.scalarJoinsCallReturnWith (resetCalls := false) top baseContext_eq layer unique
    notPrimitive
    ⟨⟨includes, incrementHeader, decrementHeader, exclusive, objectLayout, namesNodup, tagHeader,
      getters⟩, projection_eq, certificate, composites_eq, header, constructorIncludes,
      setterIncludes, objectSetHeader, setters⟩
    decrementRefinement argumentsEnvironment littleEndian structural
    (fun frame headroom => (ready frame headroom).toWith)
    ⟨(fun no => nomatch no), fun no => nomatch no⟩ call typed entry scope entryExtra headroom
    bounded

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A body with scalar field reads before a covered body whose reset blocks may hold calls returns
at the top level on placed arguments (compiler IR → C refinement, all programs).** As
`CoveredModule.scalarJoinsReturning_of_imageArguments`, for a callee `top` whose body is
`CoveredScalarJoinsReadyWith … resetCalls` at the covered fact of its owned parameters and `extra`
(`ready`), with the header facts `headerFacts` and the call laws `callLaws` of
`CoveredModule.scalarJoinsCallReturnWith`: some world carries the
`HeapBoundary` of the source state of the image in the placed memory and `ScalarHeapReady` at
that state and memory, and every closed call of `P` of the name of `top` on the source arguments
is matched, at every call continuation, by the call of the generated function on the entries of the
C arguments at the parameters that are not void. As
`CoveredModule.joinsReturning_of_imageArguments`, with `CoveredModule.scalarJoinsCallReturnWith`,
`ArgumentsRelation.presentEntries` and `CountedClightCallReturnAt.returning`.
-/
theorem CoveredModule.scalarJoinsReturning_of_imageArgumentsWith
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
    (headerFacts : CoveredScalarHeaderFacts program runtime runtimeHeader ids)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime top.declaration top.directContext top.lowered.function)
    (littleEndian : primitives.byteOrder = .little)
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection top.directContext
        top.lowered .stop
        (some ⟨(top.declaration.params.toList.filter fun parameter => !parameter.type.isVoid),
          top.code⟩))
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop} {resetCalls : Bool}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredScalarJoinsReadyWith certified program runtime ids.release.projection primitives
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
    (callLaws : CoveredScalarCallLaws primitives resetCalls P signatures)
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
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
        HeapCallPost program runtime
            (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
                Source.Model.leave top.declaration.name inputs.sources inputs.image.source)
            top.lowered.function
            (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))
            (inputs.image.target initialMemory).1 allocation := by
  obtain ⟨allocation, boundary, related, scalarHeap⟩ :=
    HeapBoundary.of_imageArguments ids.release.projection inputs initialMemory room
  refine ⟨allocation, boundary, scalarHeap, @fun _ _ call _ isCall => ?_⟩
  exact CountedClightCallReturnAt.returning
    (module.scalarJoinsCallReturnWith (frame := []) top baseContext_eq layer unique notPrimitive
      headerFacts decrementRefinement argumentsEnvironment littleEndian structural ready callLaws
      call typed
      (by rw [List.append_nil]; exact inputs.entry unshared)
      ⟨HeapImage.source_childrenPresent inputs.wellFormed, HeapImage.source_cascadeHeap _⟩
      entryExtra headroom room) isCall boundary.relation boundary.counts
    (fun _ held => by
      obtain ⟨_, _, lookup⟩ := held
      first | cases lookup | simp [HeapImage.noLocals] at lookup)
    scalarHeap (related.presentEntries (·.type.isVoid) top.declaration.params.toList) casted

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
open CertiLean.Simulation.Concrete.Heap in
open CertiLean.Source.Ownership.Invariant (ImageUnshared) in
/--
**A body with scalar field reads before a covered body with join points returns at the top level
on placed arguments (compiler IR → C refinement, all programs).** For a covered module
`P` and a callee `top` at the premises of `CoveredModule.scalarJoinsCallReturn`, whose body is
`CoveredScalarJoinsReady` at the covered fact of its owned parameters and `extra` (`ready`): for
arguments placed by a heap image (`ImageArguments`) of the parameter types (`typed`), where binding
the source arguments in the source state of the image gives a state of `extra` (`entryExtra`),
whose owned arguments share no object with each other or with the object fields of the image
(`unshared`), whose entries at the parameters that are not void (`nonvoidEntries`) are cast to the
parameter types of the generated function (`casted`), and every headroom with
`1 + (headroom + cost) < 2 ^ 31`, some world carries the `HeapBoundary` of the source state of the
image in the placed memory and `ScalarHeapReady` at that state and memory, and every closed call of
`P` of the name of `top` on the source arguments is matched, at every call continuation, by the call
of the generated function on those entries: it steps to a state that returns a value
related to the source result in a world extending the first. As
`CoveredModule.joinsReturning_of_imageArguments`, with `CoveredModule.scalarJoinsCallReturn` and
`CountedClightCallReturnAt.returning`.
-/
theorem CoveredModule.scalarJoinsReturning_of_imageArguments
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
    (getters : GetterMembers program)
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
    {cost : Nat} {extra : CertiLean.Runtime.State → Prop}
    (ready :
      ∀ (frame : List CertiLean.Runtime.Value) (headroom : Nat),
        CoveredScalarJoinsReady certified program runtime ids.release.projection primitives
          top.directContext top.declaration.type top.lowered.function signatures frame headroom
          (headroom + cost)
          (fun state =>
            CoveredFact frame
                (CertiLean.Runtime.ownedArguments
                  (top.declaration.params.toList.map (·.borrow))
                  (top.declaration.params.toList.map (·.fvarId))) state ∧
              extra state)
          top.code)
    (inputs : ImageArguments) (initialMemory : Memory.State) {headroom : Nat}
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
        ScalarHeapReady allocation inputs.image.source (inputs.image.target initialMemory).1 ∧
        HeapCallPost program runtime
            (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
                Source.Model.leave top.declaration.name inputs.sources inputs.image.source)
            top.lowered.function
            (nonvoidEntries top.declaration.params.toList (inputs.targets initialMemory))
            (inputs.image.target initialMemory).1 allocation :=
  module.scalarJoinsReturning_of_imageArgumentsWith (resetCalls := false) top baseContext_eq layer
    unique notPrimitive
    ⟨⟨includes, incrementHeader, decrementHeader, exclusive, objectLayout, namesNodup, tagHeader,
      getters⟩, projection_eq, certificate, composites_eq, header, constructorIncludes,
      setterIncludes, objectSetHeader, setters⟩
    decrementRefinement argumentsEnvironment littleEndian structural
    (fun frame headroom => (ready frame headroom).toWith) inputs initialMemory
    ⟨(fun no => nomatch no), fun no => nomatch no⟩ room typed entryExtra unshared casted

end CertiLean.CompCert.V318.Concrete.Runtime
