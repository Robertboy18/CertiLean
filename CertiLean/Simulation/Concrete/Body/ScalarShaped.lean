/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.FieldShaped
import CertiLean.Simulation.Concrete.Body.Shaped
import CertiLean.Simulation.Concrete.Data.PremisedLet

/-!
# Object `cases` with scalar and `size_t` field reads, on the states of the field invariant

`ScalarShapedReady … callee shapes claims code` certifies a body `code` of the generated function
`callee` that reads scalar and `size_t` fields of constructor objects (`let y := sproj[n, k] x` and
`let y := uproj[i] x`) next to the object `cases` of the shaped route, at the shape context `shapes`
and the claim context `claims` on the fields of locals (`Body/FieldShaped.lean`):

* `shaped`: a body certified by `ShapedBodyReady` (`Body/Shaped.lean`);
* `objectTag`: a `cases` on a local of object type, lowered to an `if` or a `switch` on
  `lean_obj_tag`, whose discriminant has a constructor shape in `shapes`, over the object-tag
  layer `ObjectTagLayer`, with every arm certified;
* `scalarProjection`, `usizeProjection`: a `let y := sproj[n, k] x` at a scalar field type and a
  `let y := uproj[i] x`, with the facts of `LocatedRecursiveWith.scalarProjectionLet` and
  `LocatedRecursiveWith.usizeProjectionLet` (`Data/ScalarProjLet.lean`) and no claim for the
  destination in `shapes` or `claims`, followed by a certified body;
* `objectProjection`: a `let y := x.i` (`oproj`) at an object type whose shape and claims follow
  from the claims of `x` (`projectionClaimed`), followed by a certified body, so that a field read
  may read a field of a projected object (`LocatedRecursiveWith.objectProjectionLet`) and an
  object `cases` may be on a field of a parameter;
* `scalarIf`: a `cases` on a local of type `UInt8`, lowered to a C `if`, with every arm certified,
  so that a field read of a `Bool` may select the arms;
* `scalarSwitch`: a `cases` on a local whose type emits as `uint8_t`, lowered to a C `switch`,
  with every arm certified, so that a field read of an enumeration may select the arms;
* `memberTailCall`: a tail call `let y := g x₁ … xₙ; return y` of a function `g` of a call table
  on local arguments, whose typed closed calls in the module keep the local reads and, from a
  source state with the field invariant, run as a call of the Clight function of `g` from every
  caller with `ScalarHeapReady` (`FundefCallRunWith ScalarHeapReady`), so that a body may end in
  the call of a member whose body reads the scalar fields of its object arguments;
* `memberLetCall`: a call `let y := g x₁ … xₙ` of a function `g` of a call table on local
  arguments, followed by a certified body, with no claim for the destination, whose typed closed
  calls keep the local reads and run from every caller with `ScalarHeapReady` to
  `ScalarHeapReady` (`FundefCallRunWith ScalarHeapReady ScalarHeapReady`), and whose closed calls
  keep the field invariant;
* `scalarLiteral`: a `let y := v` of a scalar literal (`uint8` to `usize`), with no claim for the
  destination, followed by a certified body;
* `externCall`: a call `let y := f x₁ … xₙ` of a standard extern `f` on local arguments, followed
  by a certified body, with no claim for the destination, whose typed closed calls keep the local
  reads and run from every caller with `ScalarHeapReady` to `ScalarHeapReady` (`ClightCallRunAt
  ScalarHeapReady`), and whose closed calls keep the field invariant;
* `naturalLiteral`: a `let y := n` of a natural literal below `2 ^ 32` at an object type, with no
  claim for the destination, followed by a certified body.

`ScalarShapedReadyWith.scalarHeapRecursive` is its framed simulation on the source states with
`FieldInvariant shapes claims` (`HeapInvariant shapes`, and every local meets its claims), from
every located entry with the entry premise `ScalarHeapReady` (every constructor object of the
source heap has its scalar and `size_t` areas related in its block): the `shaped` case is
`ShapedBodyReady.framedLocatedRecursiveOn` on the weaker invariant
(`LocatedRecursiveWith.of_imp`) with the premise added
(`LocatedRecursiveWith.append_entryPremises`); the `objectTag` case is
`ObjectTagLayer.casesRecursive`, whose setup call of `lean_obj_tag` keeps the premise
(`ScalarHeapReady.keepsPreserveTarget`); the projections read the fields through the premise, keep
it (`ScalarHeapReady.keepsLetAssign`) and keep the invariant
(`fieldInvariant_letPreserves_unclaimed` of `heapInvariant_letPreserves_scalarProjection` and
`heapInvariant_letPreserves_usizeProjection`); the object projection keeps the state and the
premise, and reads a field that meets the claims of its destination
(`fieldInvariant_letPreserves_projection`); the byte `if` keeps the world, the state and the
memory (`LocatedRecursiveWith.scalarIfRecursive`), and so does the byte `switch`
(`LocatedRecursiveWith.byteSwitchRecursive`); the member tail call is
`LocatedRecursiveWith.presentCallLetAt_of_lowering` from the entry premise `ScalarHeapReady` and the
field invariant, which the argument setup keeps, to no premise after the call, followed by the
`return` of `LocatedRecursiveWith.returnLocal`; the member call `let` is the same call to the
premise `ScalarHeapReady`, which the store of the result keeps
(`ScalarHeapReady.write_of_assignLocation`), with the field invariant kept by the call and by the
write of a destination without claims (`fieldInvariant_letPreserves_call`); the scalar literal is
`LocatedRecursiveWith.premisedScalarLet`, whose assignment keeps the premise
(`ScalarHeapReady.keepsLetAssign`), with a source state that the literal keeps; the extern call is
`LocatedRecursiveWith.callLetAt_of_lowering` at the premise `ScalarHeapReady`, with the same
store and invariant as the member call `let`; the natural literal is
`LocatedRecursiveWith.premisedLet` at `LocatedEntryRelation.naturalLetSimulation`, whose call of
`lean_unsigned_to_nat` preserves every block and whose source step keeps the state
(`naturalImmediateSourceResult`). At `counted = true` the entry premises are also
`CountsReady 0` (`scalarEntryPremises`), which every step keeps
(`scalarEntryPremises_keepsLetAssign`, `scalarEntryPremises_keepsPreserveTarget`), and the member
tail call starts from both (`ScalarCallReady`, `ScalarShapedReadyWith.memberTailCallRecursive`).
The results hold for every program, runtime, primitives, shape context, claim context, generated
callee and `counted`.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap
  (HeapInvariant ShapeContext ConstructorLayout ClaimContext FieldInvariant projectionClaimed
    fieldInvariant_letPreserves_projection ShapeImplies literalShape)

/--
A `let y := x.i` (`oproj`) whose result type is an object type extends a recursive simulation
`LocatedRecursiveWith` of its continuation code to the `let`, at the same root frame of `reserved`,
`rootMemory` and `returnType`, invariant, result relation, execution continuation and entry
premises `premises`, at the projection identifiers of the generated-main inline header, when
`ScalarHeapReady` is one of the premises (`scalarReady`), every premise survives the step
(`keeps`, `KeepsLetAssign`) and the `let` preserves the invariant (`preserves`): the step of
`LocatedEntryRelation.projectionLetSimulation` through `LocatedRecursiveWith.letCall`.
`certificate` gives the generated-main definitions of the program and `composites_eq` its
composite environment; `functionNames` the function's emitted names, and `compatibility` the
LP64 literal target of the direct context.
-/
theorem LocatedRecursiveWith.objectProjectionLet
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {invariant : Runtime.State → Prop}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {index : Nat}
    {objectId : FVarId}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (valueShape : declaration.value = .oproj index objectId)
    (objectType : Direct.isObjectType declaration.type = true)
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (scalarReady : ScalarHeapReady ∈ premises)
    (keeps : ∀ premise ∈ premises, KeepsLetAssign premise)
    (preserves : LetPreserves invariant primitives declaration)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
        runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
        lowered functionContinuation executionContinuation targetLocals rootAllocation
        sourceJoins sourceResult resultRelation next (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult resultRelation (.let declaration next)
      (entryPremises := premises) :=
  LocatedRecursiveWith.letCall scalarReady keeps preserves
    (fun located _ sourceTyped sourceExecution nextSimulation =>
      LocatedEntryRelation.projectionLetSimulation certificate composites_eq functionNames
        compatibility valueShape objectType located sourceTyped sourceExecution
        fun outcome _ _ valueStep preservation childLocated childTyped nextExecution =>
          nextSimulation outcome valueStep preservation childLocated childTyped nextExecution)
    nextRecursive

/--
An object `cases` of a generated function `callee`, over the object-tag layer `layer`, on a local
of object type (`objectType`) whose shape in `shapes` implies a constructor shape (`shape`),
extends recursive simulations `LocatedRecursiveWith` of its arms, which emit no join point
(`armsJoins`), on the source states of an invariant `invariant` that implies `HeapInvariant shapes`
(`implies`), from every execution continuation with the same call continuation
(`armsRecursive`), to the `cases`, at the root frame of
`reserved`, `rootMemory` and `returnType`, under the entry premises `premises` that target-only
activity keeps (`keeps`): `LocatedEntryRelation.framedObjectTagIfRecursive` or
`LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive` at empty join points, by the route
of the alternatives.
-/
theorem ObjectTagLayer.casesRecursive
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {callee : GeneratedCallee program runtime}
    {shapes : ShapeContext}
    {invariant : Runtime.State → Prop}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {layouts : List ConstructorLayout}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (layer : ObjectTagLayer program runtime)
    (compatibility : NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context)
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    (discriminantLookup : callee.directContext.localType discriminant = some discriminantType)
    (objectType : Direct.isObjectType discriminantType = true)
    (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true)
    (implies : ∀ state, invariant state → HeapInvariant shapes state)
    (armsJoins :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints callee.directContext alternative.getCode = .ok [])
    (armsRecursive :
      ∀ alternative ∈ alternatives,
        ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
            (some invariant) program runtime primitives projectionIds
            callee.directContext callee.lowered functionContinuation armContinuation targetLocals
            rootAllocation sourceJoins sourceResult resultRelation alternative.getCode
            (entryPremises := premises))
    (keeps : ∀ premise ∈ premises, KeepsPreserveTarget premise) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant)
      program runtime primitives projectionIds callee.directContext callee.lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      (entryPremises := premises) := by
  obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
  obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
    ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
  subst runtime_eq
  have absent :=
    callee.functionNames.objectTagLocalAbsent allocated
        (GeneratedMain.InlineHeaderClight.objectTagIdentifiers ids)
      identifier
  cases route : caseAlternativesUseSwitch alternatives with
  | false =>
      exact
        LocatedEntryRelation.framedObjectTagIfRecursive slice identifier leanObjectType
          compatibility absent discriminantLookup objectType
          (.of_shape slice fun state value holds =>
            HeapInvariant.discriminantShape shape state value (implies state holds))
          route armsJoins
          (fun alternative member => armsRecursive alternative member _ rfl) keeps
  | true =>
      exact
        LocatedEntryRelation.framedObjectTagSwitchJoinsRecursive slice identifier leanObjectType
          absent discriminantLookup objectType
          (.of_shape slice fun state value holds =>
            HeapInvariant.discriminantShape shape state value (implies state holds))
          route
          (by
            intro alternative member _ _ _ _ lowering armContinuation armCall
            rw [lowering.clightJoins_eq_nil (armsJoins alternative member)]
            exact
              (armsRecursive alternative member armContinuation armCall).mono_invariant
                fun _ held => held.1)
          keeps

/--
A `cases` on a local of LCNF type `UInt8` (`discriminantType`) whose alternatives the emitter
lowers to a C `if` (`route`) extends recursive simulations `LocatedRecursiveWith` of its arms,
which emit no join point (`armsJoins`), to the `cases` followed by the Clight statements
`clightTail`, at the root frame of `reserved`, `rootMemory` and `returnType`, the invariant
`invariant`, every lexical root `root` and every list of entry premises `premises`, when each arm
has it at the empty tail under the continuation of the `if` followed by `clightTail`,
`afterSourceSeq clightTail executionContinuation`: the dispatch keeps the world, the source state
and the target memory (`LocatedEntryRelation.scalarIfSimulation`), so the premises of the entry
hold at the arm. At `clightTail = []` that continuation is `executionContinuation`.
-/
theorem LocatedRecursiveWith.scalarIfRecursive
    {invariant : Runtime.State → Prop}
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
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (compatibility : NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
    (route : caseAlternativesUseSwitch alternatives = false)
    (armsJoins :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints directContext alternative.getCode = .ok [])
    (armsRecursive :
      ∀ alternative ∈ alternatives,
        LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
          runtime primitives projectionIds directContext lowered functionContinuation
          (ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
          targetLocals rootAllocation sourceJoins sourceResult resultRelation alternative.getCode
          [] root (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩)) clightTail root
      (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  intro sourceTyped sourceInvariant rootExtension rootFrame execution
  obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
  exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType armsJoins
    located sourceTyped execution fun alternative member _ armLocated armExecution =>
      withEntryPremises_iff.mp
        (armsRecursive alternative member reservedValid rootAvoids rootBelow localsUnreserved
          armLocated)
        held sourceTyped sourceInvariant rootExtension rootFrame armExecution

/--
A `cases` on a local whose LCNF type emits as `uint8_t` (`discriminantLookup`, `uint8`) and whose
alternatives the emitter lowers to a C `switch` (`route`) extends recursive simulations
`LocatedRecursiveWith` of its arms, which emit no join point (`armsJoins`), from every execution
continuation with the same call continuation (`armsRecursive`), to the `cases`, at the root frame
of `reserved`, `rootMemory` and `returnType`, the invariant `invariant` and every list of entry
premises `premises`: the dispatch keeps the world, the source state and the target memory
(`LocatedEntryRelation.scalarSwitchSimulation`), so the premises of the entry hold at the arm.
-/
theorem LocatedRecursiveWith.byteSwitchRecursive
    {invariant : Runtime.State → Prop}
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
    {returnType : Expr}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {typeName : Name}
    {resultType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {discriminantType : Expr}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    (discriminantLookup : directContext.localType discriminant = some discriminantType)
    (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
    (route : caseAlternativesUseSwitch alternatives = true)
    (armsJoins :
      ∀ alternative ∈ alternatives,
        Direct.emitJoinPoints directContext alternative.getCode = .ok [])
    (armsRecursive :
      ∀ alternative ∈ alternatives,
        ∀ armContinuation : ClightSemantics.Continuation (clightModel program runtime),
          armContinuation.callContinuation = executionContinuation.callContinuation →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
            runtime primitives projectionIds directContext lowered functionContinuation
            armContinuation targetLocals rootAllocation sourceJoins sourceResult
            resultRelation alternative.getCode (entryPremises := premises)) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some invariant) program
      runtime primitives projectionIds directContext lowered functionContinuation
      executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
      (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      (entryPremises := premises) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located
  refine withEntryPremises_iff.mpr fun held => ?_
  intro sourceTyped sourceInvariant rootExtension rootFrame execution
  exact LocatedEntryRelation.scalarSwitchSimulation (executionContinuation := executionContinuation)
    located route discriminantLookup uint8 sourceTyped execution
    (by
      intro armLoweringState armContinuation armTail tag armCode selection armJoins armLocated
        armExecution armReturn
      obtain ⟨alternative, membership, code_eq⟩ := selectAlt?_mem selection
      subst code_eq
      have armTail_eq : armTail = [] := by
        obtain ⟨surfaceJoins, initialState, finalState, emission, lowering⟩ := armJoins
        have surfaceJoins_eq : surfaceJoins = [] :=
          Except.ok.inj (emission.symm.trans (armsJoins alternative membership))
        subst surfaceJoins_eq
        rw [ToClight.lowerStatements] at lowering
        exact
          (congrArg Prod.fst
            (Except.ok.inj (show Except.ok ([], initialState) = _ from lowering))).symm
      subst armTail_eq
      exact
        withEntryPremises_iff.mp
          (armsRecursive alternative membership armContinuation armReturn reservedValid rootAvoids
            rootBelow localsUnreserved armLocated)
          held sourceTyped sourceInvariant rootExtension rootFrame armExecution)

/-- A `let` that keeps the source state (`keeps`) and preserves the heap-shape invariant
(`preserves`) preserves `FieldInvariant shapes claims` when `claims` has no claim for its
destination (`noClaims`): the heap is the same, and the written local meets no claim. -/
theorem fieldInvariant_letPreserves_unclaimed {primitives : Runtime.Primitives}
    {shapes : ShapeContext} {claims : ClaimContext} {declaration : LetDecl .impure}
    (preserves : LetPreserves (HeapInvariant shapes) primitives declaration)
    (keeps :
      ∀ state evaluatedState value,
        EvalLet (Runtime.model primitives) state declaration.type declaration.value
          evaluatedState value →
          evaluatedState = state)
    (noClaims : claims declaration.fvarId = []) :
    LetPreserves (FieldInvariant shapes claims) primitives declaration := by
  intro state evaluatedState value holds evaluation
  have preserved := preserves state evaluatedState value holds.heapInvariant evaluation
  cases keeps state evaluatedState value evaluation
  exact ⟨preserved, holds.localsClaimed.write (by
    rw [noClaims]
    exact fun _ _ member => nomatch member)⟩

/-- `ScalarHeapReady` survives the write of a source local and the assignment of a local block. -/
theorem ScalarHeapReady.write_of_assignLocation
    {ids : ProjectionHeaderClight.Identifiers}
    {composites assignedComposites : CompositeEnvironment}
    {locals : ClightSemantics.LocalEnvironmentData Block}
    {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
    {memory laterMemory : Memory.State} {fvarId : FVarId} {value : CertiLean.Runtime.Value}
    {identifier : Clight.Ident} {block : Block} {localType assignedType : Clight.CType}
    {offset : Offset} {bitfield : Bitfield} {assigned : Value}
    (ready : ScalarHeapReady allocation state memory)
    (laterRelation :
      GeneratedFunctionStateRelation ids composites locals allocation (state.write fvarId value)
        laterMemory)
    (lookup : locals identifier = some (block, localType))
    (assignment :
      Memory.assignLocation assignedComposites assignedType memory block offset bitfield assigned =
        some laterMemory) :
    ScalarHeapReady allocation (state.write fvarId value) laterMemory := by
  unfold ScalarHeapReady at ready ⊢
  intro address object objectFields usizeFields scalarBytes found payload
  have different : allocation.embedding address ≠ block := fun equal =>
    laterRelation.runtime.heapBlock_not_reserved found
      (by rw [equal]; exact laterRelation.localBlock lookup)
  exact (ready address object objectFields usizeFields scalarBytes found payload).ofAgreesAt
    (Memory.assignLocation_agreesAt_of_ne different assignment)

/-- A call `let y := g x₁ … xₙ` over the primitives with the calls `R`, contained in the closed
calls of `P` (`closed`), preserves `FieldInvariant shapes claims` when every closed call of `g` on
the values of the arguments keeps it (`kept`) and the destination has no shape or claim
(`unclaimed`, `noClaims`). For every module, call relation, call and contexts. -/
theorem fieldInvariant_letPreserves_call {primitives : Runtime.Primitives}
    {P : List (Decl .impure)} {R : Source.CallRel (Runtime.model primitives)}
    {shapes : ShapeContext} {claims : ClaimContext} {declaration : LetDecl .impure}
    {name : Name} {arguments : Array (Arg .impure)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (value_eq : declaration.value = .fap name arguments)
    (kept :
      ∀ values state finalState result,
        EvalArgs (Runtime.model primitives) state arguments.toList values →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave name values state finalState result →
          FieldInvariant shapes claims state → FieldInvariant shapes claims finalState)
    (unclaimed : shapes declaration.fvarId = none)
    (noClaims : claims declaration.fvarId = []) :
    LetPreserves (FieldInvariant shapes claims) { primitives with call := R } declaration := by
  intro state evaluatedState value before evaluation
  rw [value_eq] at evaluation
  obtain ⟨values, evaluated, called⟩ := Source.evalLet_fap_inv evaluation
  have after :=
    kept values state evaluatedState value
      (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
        (c := primitives.call) evaluated)
      (closed _ _ _ _ _ called) before
  exact ⟨after.heapInvariant.write (by
    rw [unclaimed]
    exact CertiLean.Simulation.Concrete.Heap.Shaped.none _ _),
    after.localsClaimed.write (by
      rw [noClaims]
      exact fun _ _ member => nomatch member)⟩

/-- `ScalarCallReady counted`: the precondition of a call of a member on the scalar route,
`ScalarHeapReady`, with the counts at headroom `0` (`CountsReady 0`) at `counted = true`. -/
def ScalarCallReady : Bool → BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop
  | false => ScalarHeapReady
  | true => fun allocation state memory =>
      ScalarHeapReady allocation state memory ∧ CountsReady 0 allocation state memory

/-- `scalarEntryPremises counted`: the entry premises of the scalar route, `ScalarHeapReady`, with
`CountsReady 0` at `counted = true`. -/
def scalarEntryPremises :
    Bool → List (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop)
  | false => [ScalarHeapReady]
  | true => [ScalarHeapReady, CountsReady 0]

/-- `ScalarHeapReady` is an entry premise of the scalar route. -/
theorem mem_scalarEntryPremises (counted : Bool) :
    ScalarHeapReady ∈ scalarEntryPremises counted := by
  cases counted <;> simp [scalarEntryPremises]

/-- A property of `ScalarHeapReady` and `CountsReady 0` holds for every entry premise of the
scalar route. -/
theorem scalarEntryPremises_forall
    {property : (BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) → Prop}
    (heap : property ScalarHeapReady) (counts : property (CountsReady 0)) (counted : Bool) :
    ∀ premise ∈ scalarEntryPremises counted, property premise := by
  cases counted <;> simp [scalarEntryPremises, heap, counts]

/-- Every entry premise of the scalar route survives the assignment of a `let`. -/
theorem scalarEntryPremises_keepsLetAssign (counted : Bool) :
    ∀ premise ∈ scalarEntryPremises counted, KeepsLetAssign premise :=
  scalarEntryPremises_forall (property := KeepsLetAssign) ScalarHeapReady.keepsLetAssign
    (CountsReady.keepsLetAssign 0) counted

/-- Every entry premise of the scalar route survives the setup calls of the lowering. -/
theorem scalarEntryPremises_keepsPreserveTarget (counted : Bool) :
    ∀ premise ∈ scalarEntryPremises counted, KeepsPreserveTarget premise :=
  scalarEntryPremises_forall (property := KeepsPreserveTarget) ScalarHeapReady.keepsPreserveTarget
    (fun relation extension preservation counts =>
      counts.preserveTarget relation extension preservation) counted

/-- The entry premises of the scalar route give the precondition of the calls of members. -/
theorem ScalarCallReady.of_premises {counted : Bool} {allocation : BlockAllocation}
    {state : CertiLean.Runtime.State} {memory : Memory.State}
    (held : ∀ premise ∈ scalarEntryPremises counted, premise allocation state memory) :
    ScalarCallReady counted allocation state memory := by
  cases counted
  · exact held ScalarHeapReady (by simp [scalarEntryPremises])
  · exact ⟨held ScalarHeapReady (by simp [scalarEntryPremises]),
      held (CountsReady 0) (by simp [scalarEntryPremises])⟩

/-- The setup calls of the lowering keep the precondition of the calls of members. -/
theorem ScalarCallReady.keepsPreserveTarget (counted : Bool) :
    KeepsPreserveTarget (ScalarCallReady counted) := by
  cases counted
  · exact ScalarHeapReady.keepsPreserveTarget
  · exact fun relation extension preservation ready =>
      ⟨ScalarHeapReady.keepsPreserveTarget relation extension preservation ready.1,
        ready.2.preserveTarget relation extension preservation⟩

/--
`ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
shapes claims counted code` certifies the body `code` of the generated function `callee` of the
module `P`, at `counted = true` with the member tail calls from `CountsReady 0` as well:

* a body certified by `ShapedBodyReady` at `shapes`;
* a `cases` on a local of object type, lowered to an `if` or a `switch` on `lean_obj_tag`, whose
  discriminant has a constructor shape in `shapes`, over the object-tag layer `layer` of `program`
  and `runtime`, with every arm certified;
* a `let y := sproj[n, k] x` at a scalar field type `fieldType` (`typed`) with `k` a multiple of
  the field's width (`aligned`) and `8 * n + k < 2 ^ 32` (`fit`), at little-endian primitives
  (`littleEndian`), and a `let y := uproj[i] x` at the type `usize` with `i < 2 ^ 31` (`bound`),
  at the projection identifiers of the generated-main inline header, with the generated-main
  definitions (`certificate`), the composite environment (`composites_eq`) and the scalar getters
  (`getters`) of `program`, and no claim of `shapes` or `claims` for the destination
  (`unclaimed`, `noClaims`), followed by a certified body;
* a `let y := x.i` at an object type (`objectType`) whose shape in `shapes` and claims in `claims`
  follow from the claims of `x` (`claimed`, `projectionClaimed`), followed by a certified body;
* a `cases` on a local of type `UInt8` (`discriminantType`), lowered to a C `if` (`route`), with
  every arm certified;
* a `cases` on a local whose type emits as `uint8_t` (`discriminantLookup`, `uint8`), lowered to a
  C `switch` (`route`), with every arm certified;
* a tail call `let y := g x₁ … xₙ; return y` of the Clight function of a call table `members`
  (`call`, not a self tail call, `notTail`) on arguments that are not erased (`variables`), with
  the parameter and result types of the declarations of `P` named `g` (`parameterTypes`,
  `resultType`), when every typed closed call of `g` in `P` over `primitives` on the values of the
  arguments keeps the local reads and, from a source state with `FieldInvariant shapes claims`, is
  a `FundefCallRunWith (ScalarCallReady counted)` of the function (`runs`);
* a call `let y := g x₁ … xₙ` of the Clight function of a call table `members` (`call`, not a self
  tail call, `notTail`) on arguments that are not erased (`variables`), with the parameter and
  result types of the declarations of `P` named `g` (`parameterTypes`, `resultType`) and no claim
  of `shapes` or `claims` for the destination (`unclaimed`, `noClaims`), followed by a certified
  body, when every typed closed call of `g` in `P` over `primitives` on the values of the arguments
  keeps the local reads and, from a source state with `FieldInvariant shapes claims`, is a
  `FundefCallRunWith ScalarHeapReady ScalarHeapReady` of the function (`runs`), and every closed
  call of `g` on them keeps `FieldInvariant shapes claims` (`kept`);
* a `let y := v` of a scalar literal (`scalarLiteral`), at a literal step of the primitives that
  is the concrete one (`literalRefinement`), whose shape implies that of the destination in
  `shapes` (`shape`), with no claim of `claims` for the destination (`noClaims`), followed by a
  certified body;
* a call `let y := f x₁ … xₙ` of a standard extern `f` (`call`, not a self tail call, `notTail`)
  on arguments that are not erased (`variables`), whose calls in `primitives` are calls of the
  modeled externs (`externCalls`), with the parameter types of the declarations of `P` named `f`
  (`parameterTypes`), the extern result type of the destination (`resultType`) and no claim of
  `shapes` or `claims` for the destination (`unclaimed`, `noClaims`), followed by a certified
  body, when every typed closed call of `f` in `P` over `primitives` on the values of the
  arguments keeps the local reads and, from a source state with `FieldInvariant shapes claims`, is
  a `ClightCallRunAt ScalarHeapReady` of the Clight function of `f` (`runs`), and every closed call
  of `f` on them keeps `FieldInvariant shapes claims` (`kept`);
* a `let y := n` of a natural literal (`valueShape`) below `2 ^ 32` (`range`) at an object type
  (`objectType`), whose small natural boxing has the runtime header (`literalHeader`) and whose
  literal refinement is the concrete one (`literalRefinement`), whose shape implies that of the
  destination in `shapes` (`shape`), with no claim of `claims` for the destination (`noClaims`),
  followed by a certified body.

The call `let` of a member and the extern call are at `counted = false`.
-/
inductive ScalarShapedReadyWith
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (shapes : ShapeContext)
    (claims : ClaimContext) :
    Bool → Code .impure → Prop where
  | shaped
      {counted : Bool}
      {code : Code .impure}
      (ready :
        ShapedBodyReady certified program runtime projectionIds P primitives functions callee shapes
          code) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted code
  | objectTag
      {counted : Bool}
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      {layouts : List ConstructorLayout}
      (layer : ObjectTagLayer program runtime)
      (discriminantLookup :
        callee.directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (shape : ShapeImplies (shapes discriminant) (some (.constructor layouts)) = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          ScalarShapedReadyWith certified program runtime projectionIds P primitives functions
            callee shapes claims counted alternative.getCode) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarProjection
      {counted : Bool}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {wordIndex offset : Nat}
      {objectId : FVarId}
      {fieldType : ScalarFieldType}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (getters : GetterMembers program)
      (littleEndian : primitives.byteOrder = .little)
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (unclaimed : shapes declaration.fvarId = none)
      (noClaims : claims declaration.fvarId = [])
      (nextReady :
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims counted next) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.let declaration next)
  | usizeProjection
      {counted : Bool}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (getters : GetterMembers program)
      (valueShape : declaration.value = .uproj index objectId)
      (typed : SupportedType.usize.expr = declaration.type)
      (bound : index < 2 ^ 31)
      (unclaimed : shapes declaration.fvarId = none)
      (noClaims : claims declaration.fvarId = [])
      (nextReady :
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims counted next) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.let declaration next)
  | objectProjection
      {counted : Bool}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {index : Nat}
      {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (claimed : projectionClaimed shapes claims declaration.fvarId index objectId = true)
      (nextReady :
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims counted next) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.let declaration next)
  | scalarIf
      {counted : Bool}
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      (discriminantType :
        callee.directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          ScalarShapedReadyWith certified program runtime projectionIds P primitives functions
            callee shapes claims counted alternative.getCode) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | scalarSwitch
      {counted : Bool}
      {typeName : Name}
      {resultType : Expr}
      {discriminant : FVarId}
      {alternatives : List (Alt .impure)}
      {discriminantType : Expr}
      (discriminantLookup :
        callee.directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (route : caseAlternativesUseSwitch alternatives = true)
      (armsReady :
        ∀ alternative ∈ alternatives,
          ScalarShapedReadyWith certified program runtime projectionIds P primitives functions
            callee shapes claims counted alternative.getCode) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | memberTailCall
      {counted : Bool}
      {declaration : LetDecl .impure}
      {members : Name → Option Clight.Function}
      (call : CallLet program callee.directContext callee.lowered.function members declaration)
      (notTail :
        Direct.isTailCall callee.directContext (.let declaration (.return declaration.fvarId)) =
          false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (runs :
        ∀ values state finalState result,
          EvalArgs (Runtime.model primitives) state call.arguments.toList values →
          typedCalls P
              (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave)
              call.name values state finalState result →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              (FieldInvariant shapes claims state →
                FundefCallRunWith (ScalarCallReady counted) (fun _ _ _ => True) program runtime
                  projectionIds (.internal call.function) (call.function.parameters.map Prod.snd)
                  (ModuleResultTyped P call.name) values state finalState result)) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.let declaration (.return declaration.fvarId))
  | memberLetCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {members : Name → Option Clight.Function}
      (call : CallLet program callee.directContext callee.lowered.function members declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (resultType : CallResultType.checkModule P call.name declaration.type = true)
      (unclaimed : shapes declaration.fvarId = none)
      (noClaims : claims declaration.fvarId = [])
      (runs :
        ∀ values state finalState result,
          EvalArgs (Runtime.model primitives) state call.arguments.toList values →
          typedCalls P
              (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave)
              call.name values state finalState result →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              (FieldInvariant shapes claims state →
                FundefCallRunWith ScalarHeapReady ScalarHeapReady program runtime projectionIds
                  (.internal call.function) (call.function.parameters.map Prod.snd)
                  (ModuleResultTyped P call.name) values state finalState result))
      (kept :
        ∀ values state finalState result,
          EvalArgs (Runtime.model primitives) state call.arguments.toList values →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave call.name values state finalState result →
            FieldInvariant shapes claims state → FieldInvariant shapes claims finalState)
      (nextReady :
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims false next) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims false (.let declaration next)
  | scalarLiteral
      {counted : Bool}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : LitValue}
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (shape : ShapeImplies (literalShape literal) (shapes declaration.fvarId) = true)
      (noClaims : claims declaration.fvarId = [])
      (nextReady :
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims counted next) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.let declaration next)
  | externCall
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {members : Name → Option Clight.Function}
      (call :
        ExternCallLet program callee.directContext callee.lowered.function members declaration)
      (notTail : Direct.isTailCall callee.directContext (.let declaration next) = false)
      (parameterTypes :
        CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
          true)
      (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
      (externCalls :
        ∀ arguments state finalState result,
          primitives.call call.name arguments state finalState result →
            Source.Model.Prim call.name arguments state finalState result)
      (resultType : CallResultType.checkExtern P call.name declaration.type = true)
      (unclaimed : shapes declaration.fvarId = none)
      (noClaims : claims declaration.fvarId = [])
      (runs :
        ∀ values state finalState result,
          EvalArgs (Runtime.model primitives) state call.arguments.toList values →
          typedCalls P
              (Source.closedCall (rt := Runtime.model primitives) P primitives.call
                Source.Model.enter Source.Model.leave)
              call.name values state finalState result →
            (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
              (FieldInvariant shapes claims state →
                ClightCallRunAt ScalarHeapReady program runtime projectionIds call.function
                  (ModuleResultTyped P call.name) values state finalState result))
      (kept :
        ∀ values state finalState result,
          EvalArgs (Runtime.model primitives) state call.arguments.toList values →
          Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave call.name values state finalState result →
            FieldInvariant shapes claims state → FieldInvariant shapes claims finalState)
      (nextReady :
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims false next) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims false (.let declaration next)
  | naturalLiteral
      {counted : Bool}
      {declaration : LetDecl .impure}
      {next : Code .impure}
      {literal : Nat}
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (literalRefinement : Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (shape : ShapeImplies (literalShape (.nat literal)) (shapes declaration.fvarId) = true)
      (noClaims : claims declaration.fvarId = [])
      (nextReady :
        ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
          shapes claims counted next) :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted (.let declaration next)

/-- `ScalarShapedReady certified program runtime projectionIds P primitives functions callee shapes
claims code`: `ScalarShapedReadyWith` at `counted = false`. -/
abbrev ScalarShapedReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (P : List (Decl .impure))
    (primitives : Runtime.Primitives)
    (functions : Name → Option Clight.Function)
    (callee : GeneratedCallee program runtime)
    (shapes : ShapeContext)
    (claims : ClaimContext) :
    Code .impure → Prop :=
  ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee shapes
    claims false

namespace ScalarShapedReadyWith

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
  {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
  {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
  {certified :
    Program.Certificate moduleName declarationNames output resolved runtimeBoundary
      LP64ClightContext.context runtimeHeader main}
  {program : CheckedProgram} {runtime : Runtime.Interface}
  {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
  {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
  {shapes : ShapeContext} {claims : ClaimContext}

/-- A certified body emits no join point outside the arms of its `cases`. -/
theorem emitJoinPoints_eq
    {callee : GeneratedCallee program runtime}
    {counted : Bool}
    {code : Code .impure}
    (ready :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted code) :
    Direct.emitJoinPoints callee.directContext code = .ok [] := by
  induction ready with
  | shaped ready => exact ready.emitJoinPoints_eq
  | objectTag => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarProjection _ _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | usizeProjection _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | objectProjection _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarIf => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | scalarSwitch => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | memberTailCall => simp [Direct.emitJoinPoints, Pure.pure, Except.pure]
  | memberLetCall _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | scalarLiteral _ _ _ _ _ _ nextJoins => simpa only [Direct.emitJoinPoints] using nextJoins
  | externCall _ _ _ _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins
  | naturalLiteral _ _ _ _ _ _ _ _ nextJoins =>
      simpa only [Direct.emitJoinPoints] using nextJoins

/--
The member tail call `let y := g x₁ … xₙ; return y` of the scalar route at the entry premises
`scalarEntryPremises counted`: `LocatedRecursiveWith.presentCallLetAt_of_lowering` from
`ScalarCallReady counted` (`ScalarCallReady.of_premises`) and the field invariant, which the
argument setup keeps (`ScalarCallReady.keepsPreserveTarget`), to no premise after the call,
followed by the `return` of `LocatedRecursiveWith.returnLocal`.
-/
theorem memberTailCallRecursive
    {callee : GeneratedCallee program runtime}
    {counted : Bool}
    {declaration : LetDecl .impure}
    {members : Name → Option Clight.Function}
    (call : CallLet program callee.directContext callee.lowered.function members declaration)
    (notTail :
      Direct.isTailCall callee.directContext (.let declaration (.return declaration.fvarId)) =
        false)
    (parameterTypes :
      CallParameterTypes.checkModule callee.directContext P call.name call.arguments.toList =
        true)
    (variables : ∀ argument ∈ call.arguments.toList, argument ≠ .erased)
    (resultType : CallResultType.checkModule P call.name declaration.type = true)
    (runs :
      ∀ values state finalState result,
        EvalArgs (Runtime.model primitives) state call.arguments.toList values →
        typedCalls P
            (Source.closedCall (rt := Runtime.model primitives) P primitives.call
              Source.Model.enter Source.Model.leave)
            call.name values state finalState result →
          (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
            (FieldInvariant shapes claims state →
              FundefCallRunWith (ScalarCallReady counted) (fun _ _ _ => True) program runtime
                projectionIds (.internal call.function) (call.function.parameters.map Prod.snd)
                (ModuleResultTyped P call.name) values state finalState result))
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {returnType : Expr}
    (returnsReady :
      ReturnTypeReadiness.CodeReady callee.directContext returnType
        (.let declaration (.return declaration.fvarId)))
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩)
      (some (FieldInvariant shapes claims))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      (.let declaration (.return declaration.fvarId))
      (entryPremises := scalarEntryPremises counted) := by
  refine LocatedRecursiveWith.introWith
    fun premises located held typed holds extension preserved execution => ?_
  exact
    (LocatedRecursiveWith.presentCallLetAt_of_lowering
      (frame := some ⟨reserved, rootMemory, returnType⟩) (invariant := none)
      (primitives := { primitives with call := R })
      (pre := fun allocation state memory =>
        ScalarCallReady counted allocation state memory ∧ FieldInvariant shapes claims state)
      (post := fun _ _ _ => True)
      (fun _ _ _ _ _ relation _ _ later _ preservation ready =>
        ⟨ScalarCallReady.keepsPreserveTarget counted relation.runtime later preservation ready.1,
          ready.2⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      call.toCallLetTarget.toFundef.toPresent
      (fun values state finalState result evaluated called =>
        let ⟨reads, run⟩ :=
          runs values state finalState result
            (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
              (c := primitives.call) evaluated)
            ⟨called.1, closed _ _ _ _ _ called.2⟩
        ⟨reads, fun reserved allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary relation ready =>
          run ready.2 reserved allocation memory argumentValues caller callerLocals
            callerTemps continuation temporary relation ready.1⟩)
      notTail (CallParameterTypes.of_checkModule parameterTypes)
      (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
        variables)
      (by
        intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
        exact ⟨_, _, call.toFundef.lowering_setup destination argumentsEmission
          argumentsLength argumentsLowering fresh⟩)
      (fun _ _ _ result _ => CallResultType.of_checkModule resultType result) trivial
      (LocatedRecursiveWith.append_entryPremises [fun _ _ _ => True]
        (LocatedRecursiveWith.returnLocal (frame := some ⟨reserved, rootMemory, returnType⟩)
          returnsReady.letDecl_next.returned))
      ).elim_entryPremise premises located ⟨ScalarCallReady.of_premises held, holds⟩
        typed trivial extension preserved execution

/--
**The framed simulation of a certified body with scalar and `size_t` field reads, on the states
of the heap-shape invariant.**

Let `callee` be a generated function of the module `P` in the checked program `program` assembled
from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`). For every call relation `R` contained in the closed calls of `P`
over `primitives` whose typed calls refine (`CallsRefine P functions R`), every body `code`
certified by `ScalarShapedReadyWith` at the shapes `shapes`, the claims `claims` and `counted`
whose returns have the representation of `returnType` has, in `callee.lowered` at `returnType`
over the primitives with calls `R`, a framed simulation on the source states with
`FieldInvariant shapes claims` (the result relation of `FramedLocatedRecursiveOn`), from every
located entry with the entry premises `scalarEntryPremises counted`,
at every function and execution continuation, entry locals allocated by the function entry of
`callee.lowered.function` (`allocated`), root world, `reserved` blocks, root memory, join
environment and source result.
-/
theorem scalarHeapRecursive
    {callee : GeneratedCallee program runtime}
    {counted : Bool}
    {code : Code .impure}
    (ready :
      ScalarShapedReadyWith certified program runtime projectionIds P primitives functions callee
        shapes claims counted code)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries : CallsRefineEntries program runtime projectionIds P functions R)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    (allocated :
      ClightSemantics.FunctionEntry1LocalAllocation (clightModel program runtime)
        callee.lowered.function targetLocals)
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })} :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, returnType⟩) (some (FieldInvariant shapes claims))
      program runtime { primitives with call := R } projectionIds callee.directContext
      callee.lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult
      (RootFrame.resultRelation (some ⟨reserved, rootMemory, returnType⟩)
        (ResultRelation program runtime { primitives with call := R } projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation))
      code (entryPremises := scalarEntryPremises counted) := by
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      NatLiteralTargetCompatibility callee.directContext LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  induction ready generalizing executionContinuation with
  | shaped ready =>
      exact LocatedRecursiveWith.append_entryPremises (scalarEntryPremises _)
        (LocatedRecursiveWith.of_imp (fun _ holds => holds.heapInvariant)
          (ready.framedLocatedRecursiveOn checkedProgramInput baseContext_eq closed refined
            entries returnsReady allocated))
  | objectTag layer discriminantLookup objectType shape armsReady armsRecursive =>
      exact
        ObjectTagLayer.casesRecursive layer compatibility allocated discriminantLookup objectType
          shape (fun _ holds => holds.heapInvariant)
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member armContinuation armCall => by
            have arm :=
              armsRecursive alternative member (executionContinuation := armContinuation)
                (returnsReady.alternative member)
            rw [armCall] at arm
            exact arm)
          (scalarEntryPremises_keepsPreserveTarget _)
  | scalarProjection projectionIds_eq certificate composites_eq getters littleEndian valueShape
      typed aligned fit unclaimed noClaims _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.scalarProjectionLet (primitives := { primitives with call := R })
          certificate composites_eq getters callee.functionNames compatibility valueShape typed
          aligned fit littleEndian (mem_scalarEntryPremises _)
          (scalarEntryPremises_keepsLetAssign _)
          (fieldInvariant_letPreserves_unclaimed
            (heapInvariant_letPreserves_scalarProjection valueShape unclaimed)
            (fun _ _ _ evaluation => by
              rw [valueShape] at evaluation
              obtain ⟨_, _, projection⟩ :=
                (EvalLet.scalarProjection_iff _ _ _ _ _ _ _ _).mp evaluation
              exact CertiLean.Runtime.ScalarProjection.preservesState projection)
            noClaims)
          (nextRecursive returnsReady.letDecl_next)
  | usizeProjection projectionIds_eq certificate composites_eq getters valueShape typed bound
      unclaimed noClaims _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.usizeProjectionLet (primitives := { primitives with call := R })
          certificate composites_eq getters callee.functionNames compatibility valueShape typed
          bound (mem_scalarEntryPremises _) (scalarEntryPremises_keepsLetAssign _)
          (fieldInvariant_letPreserves_unclaimed
            (heapInvariant_letPreserves_usizeProjection valueShape unclaimed)
            (fun _ _ _ evaluation => by
              rw [valueShape] at evaluation
              obtain ⟨_, _, projection⟩ :=
                (EvalLet.usizeProjection_iff _ _ _ _ _ _ _).mp evaluation
              exact CertiLean.Runtime.USizeProjection.preservesState projection)
            noClaims)
          (nextRecursive returnsReady.letDecl_next)
  | objectProjection projectionIds_eq certificate composites_eq valueShape objectType claimed _
      nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedRecursiveWith.objectProjectionLet (primitives := { primitives with call := R })
          certificate composites_eq callee.functionNames compatibility valueShape objectType
          (mem_scalarEntryPremises _) (scalarEntryPremises_keepsLetAssign _)
          (fieldInvariant_letPreserves_projection valueShape claimed)
          (nextRecursive returnsReady.letDecl_next)
  | scalarIf discriminantType route armsReady armsRecursive =>
      exact
        LocatedRecursiveWith.scalarIfRecursive compatibility discriminantType route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member =>
            armsRecursive alternative member (returnsReady.alternative member))
  | scalarSwitch discriminantLookup uint8 route armsReady armsRecursive =>
      exact
        LocatedRecursiveWith.byteSwitchRecursive discriminantLookup uint8 route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member armContinuation armCall => by
            have arm :=
              armsRecursive alternative member (executionContinuation := armContinuation)
                (returnsReady.alternative member)
            rw [armCall] at arm
            exact arm)
  | memberTailCall call notTail parameterTypes variables resultType runs =>
      exact memberTailCallRecursive call notTail parameterTypes variables resultType runs closed
        returnsReady
  | memberLetCall call notTail parameterTypes variables resultType unclaimed noClaims runs kept _
      nextRecursive =>
      refine LocatedRecursiveWith.intro_entryPremise
        fun premises located entry typed holds extension preserved execution => ?_
      exact
        (LocatedRecursiveWith.presentCallLetAt_of_lowering
          (frame := some ⟨reserved, rootMemory, returnType⟩)
          (invariant := some (FieldInvariant shapes claims))
          (primitives := { primitives with call := R })
          (pre := fun allocation state memory =>
            ScalarHeapReady allocation state memory ∧ FieldInvariant shapes claims state)
          (post := ScalarHeapReady)
          (fun _ _ _ _ _ relation _ _ later _ preservation ready =>
            ⟨ScalarHeapReady.keepsPreserveTarget relation.runtime later preservation ready.1,
              ready.2⟩)
          (fun _ _ _ _ _ _ _ outcome _ _ ready =>
            ready.write_of_assignLocation outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toCallLetTarget.toFundef.toPresent
          (fun values state finalState result evaluated called =>
            let ⟨reads, run⟩ :=
              runs values state finalState result
                (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
                  (c := primitives.call) evaluated)
                ⟨called.1, closed _ _ _ _ _ called.2⟩
            ⟨reads, fun reserved allocation memory argumentValues caller callerLocals callerTemps
                continuation temporary relation ready =>
              run ready.2 reserved allocation memory argumentValues caller callerLocals
                callerTemps continuation temporary relation ready.1⟩)
          notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.toFundef.lowering_setup destination argumentsEmission
              argumentsLength argumentsLowering fresh⟩)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result)
          (fieldInvariant_letPreserves_call closed call.value_eq kept unclaimed noClaims)
          (nextRecursive returnsReady.letDecl_next)
          ).elim_entryPremise premises located ⟨entry, holds⟩ typed holds extension preserved
            execution
  | scalarLiteral literalRefinement valueShape scalarLiteral shape noClaims _ nextRecursive =>
      exact
        LocatedRecursiveWith.premisedScalarLet (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral
          (fieldInvariant_letPreserves_unclaimed
            (heapInvariant_letPreserves_literal literalRefinement valueShape shape)
            (fun _ _ _ evaluation => by
              rw [valueShape] at evaluation
              have concrete := literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation)
              cases scalarLiteral <;> cases concrete <;> rfl)
            noClaims)
          (scalarEntryPremises_keepsLetAssign _)
          (nextRecursive returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType unclaimed noClaims
      runs kept _ nextRecursive =>
      exact
        LocatedRecursiveWith.callLetAt_of_lowering
          (frame := some ⟨reserved, rootMemory, returnType⟩)
          (invariant := some (FieldInvariant shapes claims))
          (primitives := { primitives with call := R }) (good := ScalarHeapReady)
          (fun _ _ _ _ _ relation _ _ extension _ preservation ready =>
            ScalarHeapReady.keepsPreserveTarget relation.runtime extension preservation ready)
          (fun _ _ _ _ _ _ _ outcome _ _ ready =>
            ready.write_of_assignLocation outcome.finalRelation outcome.destinationLookup
              outcome.assignment)
          call.toCallLetTarget
          (fun values state finalState result evaluated called =>
            runs values state finalState result
              (Source.evalArgs_withCall (rt := Runtime.model { primitives with call := R })
                (c := primitives.call) evaluated)
              ⟨called.1, closed _ _ _ _ _ called.2⟩)
          notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination surfaceArguments _ _ argumentsEmission argumentsLength
              argumentsLowering fresh
            obtain rfl : surfaceArguments = call.surfaceArguments :=
              Except.ok.inj (argumentsEmission.symm.trans call.argumentsEmission)
            exact ⟨_, _, call.lowering_setup destination argumentsLength argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            CallResultType.of_checkExtern resultType externCalls (closed _ _ _ _ _ called))
          (fieldInvariant_letPreserves_call closed call.value_eq kept unclaimed noClaims)
          (nextRecursive returnsReady.letDecl_next)
  | naturalLiteral literalHeader literalRefinement valueShape range objectType shape noClaims _
      nextRecursive =>
      have small : _ < Runtime.smallNatBound RuntimeLimits.lean64 :=
        Nat.lt_of_lt_of_le range (by rw [Runtime.smallNatBound_lean64]; decide)
      exact
        LocatedRecursiveWith.premisedLet (scalarEntryPremises_keepsLetAssign _)
          (fieldInvariant_letPreserves_unclaimed
            (heapInvariant_letPreserves_literal literalRefinement valueShape shape)
            (fun _ _ _ evaluation => by
              rw [valueShape] at evaluation
              exact (naturalImmediateSourceResult (primitives := { primitives with call := R })
                literalRefinement small evaluation).1)
            noClaims)
          (fun located sourceTyped sourceExecution simulateNext =>
            LocatedEntryRelation.naturalLetSimulation (certified := certified)
              (primitives := { primitives with call := R })
              (functionDeclaration := callee.declaration)
              ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
              literalRefinement valueShape range objectType located sourceTyped sourceExecution
              fun edge valueStep childTyped nextExecution =>
                simulateNext edge.execution.targetExecution.allocationExtension
                  edge.execution.targetExecution.callPreservation
                  edge.execution.targetExecution.destinationLookup
                  edge.execution.targetExecution.assignment.assignResult valueStep edge.child
                  childTyped nextExecution)
          (nextRecursive returnsReady.letDecl_next)

/- The premise `runs` of `externCall` from calls that refine under `ScalarHeapReady`
(`CallsRefineAt`), for all contexts and extern calls: the extern links of the header are such
calls. -/
example {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {members : Name → Option Clight.Function}
    {directContext : Direct.Context} {caller : Clight.Function} {declaration : LetDecl .impure}
    {shapes : ShapeContext} {claims : ClaimContext}
    (refined :
      CallsRefineAt ScalarHeapReady program runtime projectionIds P members
        (Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave))
    (call : ExternCallLet program directContext caller members declaration) :
    ∀ values state finalState result,
      EvalArgs (Runtime.model primitives) state call.arguments.toList values →
      typedCalls P
          (Source.closedCall (rt := Runtime.model primitives) P primitives.call
            Source.Model.enter Source.Model.leave)
          call.name values state finalState result →
        (∀ fvarId, finalState.read fvarId = state.read fvarId) ∧
          (FieldInvariant shapes claims state →
            ClightCallRunAt ScalarHeapReady program runtime projectionIds call.function
              (ModuleResultTyped P call.name) values state finalState result) :=
  fun _ _ _ _ _ called =>
    let ⟨reads, run⟩ := refined _ _ _ _ _ called _ call.functionLookup
    ⟨reads, fun _ => run⟩

end ScalarShapedReadyWith

end CertiLean.CompCert.V318.Concrete.Runtime
