/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Body.OnceReadLet
import CertiLean.Simulation.Concrete.Body.Ready
import CertiLean.Simulation.Concrete.Data.Unbox
import CertiLean.Simulation.Concrete.Body.Let
import CertiLean.Simulation.Concrete.Heap.Counted
import CertiLean.Simulation.Concrete.Heap.ScalarSet
import CertiLean.Simulation.Concrete.SelfTail.Callee
import CertiLean.Simulation.Concrete.Call.WarmLet
import CertiLean.Simulation.Concrete.Call.OrdinaryWarm

/-!
# Module callees from certified bodies

`CalleeBodyReadyWith.framedLocatedRecursive` builds the framed located recursive simulation
(`FramedLocatedRecursive`) of a certified body (`CalleeBodyReadyWith` at `counted = false`, with a
table `pointers` of ground statics and a table `cells` of once cells) by induction on the
certificate, under every call relation contained in the closed calls of the module whose typed
calls refine and that reads the statics and the closed terms of the tables, with the ground table
placed at the root and every once cell of the table filled at the root, at every execution
continuation. `CalleeBodyReadyAt.framedLocatedRecursive` is the case of no once cell and
`CalleeBodyReady.framedLocatedRecursive` the case of no table at all. Each constructor is closed
by its step:

* `return`: `LocatedRecursiveWith.returnLocal`, with the return readiness of the body
  (`ReturnTypeReadiness.CodeReady.returned`);
* `unreachable`: `LocatedRecursiveWith.unreachable`;
* `erased`: `framedErasedLetRecursive`;
* `scalarConstructor`: `LocatedRecursiveWith.boxedScalarLet`;
* `natural`: `LocatedRecursiveWith.naturalLet`;
* `scalarLiteral`: `LocatedRecursiveWith.scalarLet`;
* `box`: `boxLetFramedRecursive`;
* `constructor`: `referenceConstructorLetFramedRecursive`;
* `constructorSetters`: `referenceConstructorLetStripFramedRecursive`, with the return readiness
  of the code after the setters (`ScalarSetChain.codeReady_tail`);
* `projection`: `LocatedRecursiveWith.projectionLet`;
* `unboxUInt32`: `LocatedRecursiveWith.unboxLet`;
* `call`: `LocatedRecursiveWith.callLet`, with `CallParameterTypes.of_checkModule`,
  `AllocationRemainingFVarReads.callArgumentsSetups_of_variables` and `CallResultType.of_checkModule`;
* `externCall`: `LocatedRecursiveWith.externCallLet`, likewise with `CallResultType.of_checkExtern`;
* `persistentInc`: `persistentIncRecursive`;
* `persistentDec`: `persistentDecRecursive`;
* `scalarIf`: `LocatedRecursiveWith.scalarIf`, the arms at the same continuation;
* `scalarSwitch`: `framedScalarSwitchRecursive`, the arms at their own continuations;
* `groundRead`: `LocatedRecursiveWith.groundReadLet`, with the table placed at the root;
* `onceRead`: `LocatedRecursiveWith.onceReadLet`, with the cell of the entry filled at the root.

`ModuleCallee.ofReady` is the `ModuleCallee` of a generated callee whose body is certified, so
a declaration of a module needs no hand-written simulation of its body; `ReadyCallee.moduleCallee`
is that callee for a module without void parameters, `ReadyCallee.entriesCallee` the
`EntriesCallee` of every module.
`lower_refines_of_callsRefine`: when every declaration of a module is a `ReadyCallee` (a generated
callee with a certified body) and the typed primitive calls refine over the function map (for
instance the header-table externs over a map linked with their header functions,
`Header.callsRefine_linkFunctions`), the closed calls of the module refine (`CallsRefine`), and
every terminating run of the body of a declaration in the closed model is a `ClightCallRun` of its
lowered function. `lower_refines` is the case where no primitive call answers a name of the map.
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

/-- `CallLetTarget.RefinesAt` at every invariant from the calls that refine under `good`
(`CallsRefineAt`). -/
theorem CallsRefineAt.callLetRefinesAt {good} {program} {runtime} {projectionIds} {P} {functions}
    {primitives : Runtime.Primitives} {invariant : Option (Runtime.State → Prop)}
    (refines : CallsRefineAt good program runtime projectionIds P functions primitives.call)
    {directContext} {caller} {declaration}
    (target : CallLetTarget program directContext caller functions declaration) :
    target.RefinesAt good runtime projectionIds P invariant primitives :=
  fun values state finalState result _ typed =>
    let ⟨reads, run⟩ :=
      refines target.name values state finalState result typed target.function
        target.functionLookup
    ⟨reads, fun _ => run⟩

/-- The return readiness of a chain of scalar setters gives that of its tail. -/
theorem ScalarSetChain.codeReady_tail {context : Direct.Context} {resultType : Expr}
    {target : FVarId} {tail code : Code .impure} (chain : ScalarSetChain target tail code)
    (ready : ReturnTypeReadiness.CodeReady context resultType code) :
    ReturnTypeReadiness.CodeReady context resultType tail := by
  induction chain with
  | nil => exact ready
  | scalarSet _ _ _ restReady => exact restReady ready.scalarSet_next
  | usizeSet _ _ restReady => exact restReady ready.usizeSet_next

/-- The return readiness of a `cases` gives that of the body of each of its alternatives. -/
theorem _root_.CertiLean.EmitC.ReturnTypeReadiness.CodeReady.alternative
   {context : Direct.Context} {resultType : Expr}
    {cases : Cases .impure}
      (ready : ReturnTypeReadiness.CodeReady context resultType (.cases cases))
    {alternative : Alt .impure} (member : alternative ∈ cases.alts.toList) :
    ReturnTypeReadiness.CodeReady context resultType alternative.getCode := by
  cases ready with
  | cases alternativesReady =>
      cases alternativesReady alternative member <;> assumption

namespace CalleeBodyReadyWith

/--
**The framed simulation of a certified body that reads ground statics and once cells.**

Let `callee` be a generated function of the module `P` in the checked program `program`
assembled from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`). For every call relation `R` contained in the closed calls of `P` over
`primitives` whose typed calls refine from the caller worlds that satisfy `warm`
(`CallsRefineWarm warm P functions R`), every body `code` certified by
`CalleeBodyReadyWith … false pointers cells tails` whose returns have the representation of
`returnType` (`ReturnTypeReadiness.CodeReady`) has a `FramedLocatedRecursive` simulation in
`callee.lowered` at `returnType` over the primitives with calls `R`, at every function and execution
continuation, entry locals, root world, `reserved` blocks, root memory, join environment and source
result, when:

* the table `pointers` with the source values `staticValue` is placed in the root memory at
  `reserved` blocks in the root world, each value at the IR type of the signature of its name in
  the context of `callee` (`StaticValues.PlacedAt`), and every call of the name of an entry under
  `R` leaves the state unchanged and returns the value of the name (`reads`, as under
  `Primitives.withWarmCells` at `StaticValues.stored`);
* for every entry `(c, type, slot, cell)` of the table `cells` and source values `value`, the
  value of `c` has the IR type `type` (`valueTyped`), the cell is filled with it at the root of
  the frame for every initializer symbol of the program (`RootFrame.OnceFilled`, `filled`), and
  every call of `c` under `R` leaves the state unchanged and returns it (`onceReads`, as under
  `Primitives.withWarmCells`);
* when `tails = true`, every self tail call restarts at `_start` at the root frame
  `⟨reserved, rootMemory, returnType⟩` at every continuation (`restarts`, `SelfTailRestart`);
* `warm` holds at the `reserved` blocks, the root world and the root memory, is kept along world
  extensions with memories that preserve the reserved blocks, and holds at every larger set of
  reserved blocks (`WarmRoot`). Each call then runs from its caller world at the union of the
  reserved blocks of its caller and of the frame (`CallsRefineWarm.within`). With
  `warm := fun _ _ _ => True` (`WarmRoot.true`, `CallsRefine.warm`) these are the calls that
  refine from every caller world;
* when the callee's name is the name of a declaration of `P` and another declaration of `P` has a
  different name, the typed calls of `R` refine from the arguments that the C functions take, from
  the same caller worlds (`entries`, `CallsRefineEntries.warm`): a call of another declaration of
  `P` with a void parameter (`ordinaryMemberCall`) runs from the arguments at its parameters that
  are not void.
-/
theorem framedLocatedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    {warm : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    (refined : CallsRefineWarm warm program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineWith
          (fun name => EntriesRun (ClightCallRunWarm warm program runtime projectionIds) P name) P
          functions R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {tails : Bool}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false pointers cells tails false code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    {value : Name → SourceValue}
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, returnType⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    (restarts :
      tails = true →
        ∀ (continuation : ClightSemantics.Continuation (clightModel program runtime))
          argumentArray resultId,
          SelfTailRestart (some ⟨reserved, rootMemory, returnType⟩)
            { primitives with call := R } projectionIds targetLocals rootAllocation
            (callee.placement.rebaseContinuation continuation) argumentArray resultId)
    (warmRoot : WarmRoot warm reserved rootAllocation rootMemory) :
    FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult code := by
  have namesNodup : (program.input.definitions.map Prod.fst).Nodup := by
    rw [checkedProgramInput]
    exact certified.definitionNamesNodup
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
  | «return» fvarId =>
      exact LocatedRecursiveWith.returnLocal (fvarId := fvarId) returnsReady.returned
  | unreachable type header =>
      exact
        LocatedRecursiveWith.unreachable (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ header type
  | erased boxHeader literalRefinement valueShape objectType _ nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedEntryRelation.framedErasedLetRecursive (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement valueShape objectType letPreserves_true
          ((nextRecursive returnsReady.letDecl_next).on _)
  | scalarConstructor boxHeader literalRefinement valueShape scalar fit objectType _
      nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.boxedScalarLet (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ boxHeader
          literalRefinement (by rw [valueShape]; exact .constructor scalar) fit objectType
          letPreserves_true ((nextRecursive returnsReady.letDecl_next).on _)
  | natural literalHeader literalRefinement valueShape range objectType _ nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.naturalLet (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration)
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ literalHeader
          literalRefinement valueShape range objectType letPreserves_true
          ((nextRecursive returnsReady.letDecl_next).on _)
  | scalarLiteral literalRefinement valueShape scalarLiteral _ nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.scalarLet (certified := certified)
          (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) ⟨directContext_eq⟩ literalRefinement
          valueShape scalarLiteral letPreserves_true
          ((nextRecursive returnsReady.letDecl_next).on _)
  | box includes scalarBoxHeader boxingRefinement littleEndian valueShape _ nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedEntryRelation.boxLetFramedRecursive (certified := certified)
          (primitives := { primitives with call := R }) includes scalarBoxHeader
          checkedProgramInput callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ littleEndian valueShape letPreserves_true
          ((nextRecursive returnsReady.letDecl_next).on _)
  | constructor includes setterHeader valueShape reference _ nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedEntryRelation.referenceConstructorLetFramedRecursive
          (certified := certified) (functionDeclaration := callee.declaration) includes
          checkedProgramInput directContext_eq callee.functionNames setterHeader valueShape
          reference letPreserves_true ((nextRecursive returnsReady.letDecl_next).on _)
  | @constructorSetters declaration next _ _ includes setterIncludes setterHeader setters
      littleEndian valueShape reference _ nextRecursive =>
      exact
        LocatedEntryRelation.referenceConstructorLetStripFramedRecursive
          (certified := certified) (primitives := { primitives with call := R })
          (functionDeclaration := callee.declaration) includes setterIncludes
          ⟨checkedProgramInput, directContext_eq, callee.functionNames⟩ setterHeader setters
          littleEndian valueShape reference
          (nextRecursive
            ((ScalarSetChain.strip_chain declaration.fvarId next).codeReady_tail
              returnsReady.letDecl_next))
  | projection projectionIds_eq certificate composites_eq valueShape objectType _
      nextRecursive =>
      subst projectionIds_eq
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.projectionLet
          (primitives := { primitives with call := R }) certificate composites_eq
          callee.functionNames compatibility valueShape objectType letPreserves_true
          ((nextRecursive returnsReady.letDecl_next).on _)
  | unboxUInt32 projectionIds_eq certificate boxingRefinement valueShape declarationType _
      nextRecursive =>
      subst projectionIds_eq
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.unboxLet
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ .uint32 valueShape declarationType
          letPreserves_true ((nextRecursive returnsReady.letDecl_next).on _)
  | unboxNarrow projectionIds_eq certificate boxingRefinement valueShape narrow _ nextRecursive =>
      subst projectionIds_eq
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.unboxLet
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ (.narrow narrow) valueShape rfl
          letPreserves_true ((nextRecursive returnsReady.letDecl_next).on _)
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      exact LocatedRecursiveWith.drop_warmWithin warmRoot.root <|
        LocatedRecursiveWith.callLetAt_of_lowering (invariant := none)
          (fun _ _ _ _ _ _ _ _ later _ existing within => within.existing later existing)
          (fun _ _ _ _ _ _ _ outcome _ _ within =>
            within.assign outcome.destinationLookup outcome.assignment)
          call.toCallLetTarget
          ((refined.within warmRoot.transport warmRoot.mono).callLetRefinesAt _)
          notTail (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result) trivial
          ((nextRecursive returnsReady.letDecl_next).append_entryPremises _)
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      exact LocatedRecursiveWith.drop_warmWithin warmRoot.root <|
        LocatedRecursiveWith.callLetAt_of_lowering (invariant := none)
          (fun _ _ _ _ _ _ _ _ later _ existing within => within.existing later existing)
          (fun _ _ _ _ _ _ _ outcome _ _ within =>
            within.assign outcome.destinationLookup outcome.assignment)
          call.toCallLetTarget
          ((refined.within warmRoot.transport warmRoot.mono).callLetRefinesAt _)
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
          trivial ((nextRecursive returnsReady.letDecl_next).append_entryPremises _)
  | persistentInc _ nextRecursive =>
      exact
        LocatedEntryRelation.persistentIncRecursive
          (nextRecursive returnsReady.increment_next)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact
        LocatedEntryRelation.persistentDecRecursive
          (primitives := { primitives with call := R })
          ⟨decrementRefinement.decrement, decrementRefinement.delete⟩
          (nextRecursive returnsReady.decrement_next)
  | scalarIf discriminantType route armsReady armsRecursive =>
      exact
        LocatedRecursiveWith.scalarIf compatibility
          discriminantType route
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member =>
            armsRecursive alternative member (returnsReady.alternative member))
  | scalarSwitch route discriminantLookup uint8 armsReady armsRecursive =>
      exact
        LocatedEntryRelation.framedScalarSwitchRecursive route
          discriminantLookup uint8
          (fun alternative member => (armsReady alternative member).emitJoinPoints_eq)
          (fun alternative member armContinuation _ =>
            armsRecursive alternative member (executionContinuation := armContinuation)
              (returnsReady.alternative member))
  | inc counted_eq => exact absurd counted_eq Bool.false_ne_true
  | pap counted_eq => exact absurd counted_eq Bool.false_ne_true
  | groundRead member valueShape objectType notCurrent infoRequired callMode referenceMode
      parameters signatureObject identifierResolution notLocal _ nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.groundReadLet (statics := ⟨pointers, staticValue⟩) valueShape
          objectType notCurrent infoRequired callMode referenceMode parameters signatureObject
          identifierResolution notLocal member placed (reads _ member) letPreserves_true
          ((nextRecursive returnsReady.letDecl_next).on _)
  | onceRead member valueShape surfaceEmission slotLowering readName notCurrent infoRequired
      callMode referenceMode parameters onceResolution cellIdentifiers slotResolution
      cellResolution initResolution notLocal onceMember separated stateOffset initDefined _
      nextRecursive =>
      obtain ⟨_, initSymbol⟩ :=
        Global.ofDefinitions_findSymbol_of_name_mem program.input.publicNames
          program.input.definitions _ initDefined
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.onceReadLet valueShape (valueTyped _ member) surfaceEmission
          slotLowering readName notCurrent infoRequired callMode referenceMode parameters
          onceResolution cellIdentifiers slotResolution cellResolution initResolution notLocal
          namesNodup onceMember separated stateOffset (filled member initSymbol)
          (onceReads _ member) letPreserves_true ((nextRecursive returnsReady.letDecl_next).on _)
  | arrayCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | selfTail allowed site header =>
      exact callee.selfTailFramed checkedProgramInput baseContext_eq site header (restarts allowed)
  | scalarGroundRead member valueShape surfaceEmission slotLowering notCurrent infoRequired
      callMode referenceMode parameters signature identifierResolution notLocal _
      nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.scalarGroundReadLet (statics := ⟨pointers, staticValue⟩) valueShape
          surfaceEmission slotLowering notCurrent infoRequired callMode referenceMode parameters
          signature identifierResolution notLocal member placed (reads _ member)
          letPreserves_true ((nextRecursive returnsReady.letDecl_next).on _)
  | rowCall call notTail outside variables resultTyped _ nextRecursive =>
      exact LocatedRecursiveWith.drop_warmWithin warmRoot.root <|
        LocatedRecursiveWith.callLetAt_of_lowering (invariant := none)
          (fun _ _ _ _ _ _ _ _ later _ existing within => within.existing later existing)
          (fun _ _ _ _ _ _ _ outcome _ _ within =>
            within.assign outcome.destinationLookup outcome.assignment)
          call.toCallLetTarget
          ((refined.within warmRoot.transport warmRoot.mono).callLetRefinesAt _)
          notTail (fun d member same => absurd same (outside d member))
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (by
            intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
            exact ⟨_, _, call.lowering_setup destination argumentsEmission argumentsLength
              argumentsLowering fresh⟩)
          (fun _ _ _ _ called _ =>
            resultTyped _ _ _ _
              (.inl (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))))
          trivial ((nextRecursive returnsReady.letDecl_next).append_entryPremises _)
  | selfTailBuffered allowed site => exact callee.selfTailBufferedFramed site (restarts allowed)
  | isShared counted_eq => exact absurd counted_eq Bool.false_ne_true
  | setTag counted_eq => exact absurd counted_eq Bool.false_ne_true
  | objectSet counted_eq => exact absurd counted_eq Bool.false_ne_true
  | checkedDec allowed => exact absurd allowed Bool.false_ne_true
  | externalDec allowed => exact absurd allowed Bool.false_ne_true
  | ordinaryMemberCall call found internal notTail parameterTypes variables declared mask
      resultType caller other _ nextRecursive =>
      obtain ⟨d, member, named⟩ := declared
      exact LocatedRecursiveWith.ordinaryCallLetWarm (primitives := { primitives with call := R })
        warmRoot (entries caller ⟨d, member, fun same => other (named.symm.trans same)⟩) call found
        internal notTail parameterTypes variables ⟨d, member, named⟩ mask resultType
        (nextRecursive returnsReady.letDecl_next)
  | natCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))
  | presentedPrimitiveCall allowed => exact absurd allowed Bool.false_ne_true
  | exactCall _ call _ _ _ outside stuck =>
      exact LocatedRecursiveWith.of_stuckCall call.value_eq fun _ _ _ _ called =>
        stuck _ _ _ _ (Source.prim_of_closedCall_outside outside (closed _ _ _ _ _ called))

end CalleeBodyReadyWith

/--
**The framed simulation of a certified body that reads ground statics.**

`CalleeBodyReadyWith.framedLocatedRecursive` at no once cell (`CalleeBodyReadyAt`): every body
certified by `CalleeBodyReadyAt … false pointers` has a `FramedLocatedRecursive` simulation in
`callee.lowered` when the table `pointers` with the values `staticValue` is placed at the root
(`StaticValues.PlacedAt`, at the signatures of the context of `callee`) and every call of the
name of an entry under `R` returns its value (`reads`).
-/
theorem CalleeBodyReadyAt.framedLocatedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineEntries program runtime projectionIds P functions R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    (ready :
      CalleeBodyReadyAt certified program runtime projectionIds P primitives functions callee false
        pointers code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt callee.directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1) :
    FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult code :=
  CalleeBodyReadyWith.framedLocatedRecursive checkedProgramInput baseContext_eq closed
    (refined.warm _) (fun caller others => (entries caller others).warm _) ready returnsReady placed
    reads (value := staticValue)
    (fun _ member => nomatch member) (fun member => nomatch member)
    (fun _ member => nomatch member) (fun allowed => nomatch allowed) (.true _ _ _)

/--
**The framed simulation of a certified body.**

Let `callee` be a generated function of the module `P` in the checked program `program`
assembled from `certified` (`checkedProgramInput`), emitted in the context of the function section
`resolved` (`baseContext_eq`). For every call relation `R` contained in the closed calls of `P`
over `primitives` whose typed calls refine (`CallsRefine P functions R`), every body `code`
certified by `CalleeBodyReady` whose returns have the representation of `returnType`
(`ReturnTypeReadiness.CodeReady`) has a `FramedLocatedRecursive` simulation in `callee.lowered` at
`returnType` over the primitives with calls `R`, at every function and execution continuation,
entry locals, root world, `reserved` blocks, root memory, join environment and source result. It
is `CalleeBodyReadyAt.framedLocatedRecursive` at the empty table (`StaticValues.placed_nil`).
-/
theorem CalleeBodyReady.framedLocatedRecursive
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    {callee : GeneratedCallee program runtime}
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    {R : Source.CallRel (Runtime.model primitives)}
    (closed :
      ∀ name arguments state finalState result, R name arguments state finalState result →
        Source.closedCall (rt := Runtime.model primitives) P primitives.call Source.Model.enter
          Source.Model.leave name arguments state finalState result)
    (refined : CallsRefine program runtime projectionIds P functions R)
    (entries :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        CallsRefineEntries program runtime projectionIds P functions R)
    {code : Code .impure}
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee code)
    {returnType : Expr}
    (returnsReady : ReturnTypeReadiness.CodeReady callee.directContext returnType code)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model { primitives with call := R })} :
    FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult code :=
  CalleeBodyReadyAt.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined entries
    ready returnsReady (staticValue := fun _ => .tagged 0) (StaticValues.placed_nil _ _ _ _ _)
    fun _ member => nomatch member

/--
**A module callee from a certified body.**

The generated callee `callee` of a declaration of the module `P`, in the checked program
`program` assembled from `certified` (`checkedProgramInput`) and emitted in the context of the
function section `resolved` (`baseContext_eq`), whose Clight function `functions` maps its name
to (`functionLookup`), is a `ModuleCallee` when its body is certified (`CalleeBodyReady`): the
framed simulation of the body under every call relation of the closed calls of `P` whose typed
calls refine is `CalleeBodyReady.framedLocatedRecursive`, at the declaration's result type, whose
representation every return of the body has (`GeneratedCallee.returnTypesReady`), when no
declaration of `P` has a void parameter (`nonvoid`), needed only when the callee's name is the name
of a declaration of `P` and another declaration of `P` has a different name: the calls then also
refine from the arguments that the C functions take (`CallsRefineWith.entries_of_nonvoid`). For a
module of one declaration that is the callee the premise holds at once. `EntriesCallee.ofReady`
needs no such premise.
-/
def ModuleCallee.ofReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup : functions callee.declaration.name = some callee.lowered.function)
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee
        callee.code)
    (nonvoid :
      (∃ d ∈ P, d.name = callee.declaration.name) → (∃ d ∈ P, d.name ≠ callee.declaration.name) →
        ∀ d ∈ P, ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false) :
    ModuleCallee program runtime projectionIds P primitives functions callee.declaration where
  callee := callee
  declaration_eq := rfl
  functionLookup := functionLookup
  recursive _ closed refined _ _ _ _ _ _ :=
    ready.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined
      (fun caller others =>
        CallsRefineWith.entries_of_nonvoid (run := ClightCallRun program runtime projectionIds)
          (nonvoid caller others) refined)
      callee.returnTypesReady

/--
**An entries callee from a certified body.** Under the premises of `ModuleCallee.ofReady`, the
generated callee `callee` is an `EntriesCallee`: under every call relation of the closed calls of
`P` whose typed calls refine from all the arguments and from the arguments that the C functions
take, the framed simulation of the body is `CalleeBodyReady.framedLocatedRecursive`, whose calls of
a declaration of `P` with a void parameter (`ordinaryMemberCall`) take the second form.
-/
def EntriesCallee.ofReady
    {moduleName : Name}
    {declarationNames : Array Name}
    {output : String}
    {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {P : List (Decl .impure)}
    {primitives : Runtime.Primitives}
    {functions : Name → Option Clight.Function}
    (callee : GeneratedCallee program runtime)
    (checkedProgramInput : program.input = certified.program)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (functionLookup : functions callee.declaration.name = some callee.lowered.function)
    (ready :
      CalleeBodyReady certified program runtime projectionIds P primitives functions callee
        callee.code) :
    EntriesCallee program runtime projectionIds P primitives functions callee.declaration where
  callee := callee
  declaration_eq := rfl
  functionLookup := functionLookup
  recursive _ closed refined entries _ _ _ _ _ _ :=
    ready.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined
      (fun _ _ => entries) callee.returnTypesReady

/--
A declaration `declaration` of the module `P`, compiled to a generated callee with a certified
body: the generated callee `callee` of `declaration`, emitted in the context of the function
section `resolved` (`baseContext_eq`), whose lowered Clight function `functions` maps the name of
`declaration` to (`functionLookup`), and the certificate of its body (`CalleeBodyReady`), which
`BodyModule.validate_sound` gives from one kernel evaluation of the body validator.
-/
structure ReadyCallee
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers) (P : List (Decl .impure))
    (primitives : Runtime.Primitives) (functions : Name → Option Clight.Function)
    (declaration : Decl .impure) : Type where
  /-- The generated callee of `declaration`. -/
  callee : GeneratedCallee program runtime
  /-- The callee is the one of `declaration`. -/
  declaration_eq : callee.declaration = declaration
  /-- The callee is emitted in the context of the function section `resolved`. -/
  baseContext_eq : callee.baseContext = resolved.context runtimeBoundary
  /-- `functions` maps the name of `declaration` to the lowered function of the callee. -/
  functionLookup : functions declaration.name = some callee.lowered.function
  /-- The body of the callee is certified. -/
  ready :
    CalleeBodyReady certified program runtime projectionIds P primitives functions callee
      callee.code

/-- The `ModuleCallee` of a `ReadyCallee` over a checked program assembled from the certificate
(`checkedProgramInput`), when no declaration of `P` has a void parameter (`nonvoid`):
`ModuleCallee.ofReady` at its callee. The calls of the declarations of `P` then run from all
their arguments; `ReadyCallee.entriesCallee` is the form without the premise. -/
def ReadyCallee.moduleCallee
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (ready : ReadyCallee certified program runtime projectionIds P primitives functions declaration)
    (checkedProgramInput : program.input = certified.program)
    (nonvoid : ∀ d ∈ P, ∀ parameter ∈ d.params.toList, parameter.type.isVoid = false) :
    ModuleCallee program runtime projectionIds P primitives functions declaration :=
  ready.declaration_eq ▸
    ModuleCallee.ofReady ready.callee checkedProgramInput ready.baseContext_eq
      (by rw [ready.declaration_eq]; exact ready.functionLookup) ready.ready fun _ _ => nonvoid

/-- The `EntriesCallee` of a `ReadyCallee` over a checked program assembled from the certificate
(`checkedProgramInput`): `EntriesCallee.ofReady` at its callee. -/
def ReadyCallee.entriesCallee
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    {declaration : Decl .impure}
    (ready : ReadyCallee certified program runtime projectionIds P primitives functions declaration)
    (checkedProgramInput : program.input = certified.program) :
    EntriesCallee program runtime projectionIds P primitives functions declaration :=
  ready.declaration_eq ▸
    EntriesCallee.ofReady ready.callee checkedProgramInput ready.baseContext_eq
      (by rw [ready.declaration_eq]; exact ready.functionLookup) ready.ready

/-- No call of `primitives` that answers only names that `functions` does not map answers the
name of a declaration of `P` whose declarations are all `ReadyCallee`s of `functions`, which maps
each of their names. -/
theorem outside_of_eq_none
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (primitiveCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → functions name = none) :
    ∀ name arguments state finalState result,
      primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name :=
  fun _ _ _ _ _ primitive d member same => by
    have unmapped := primitiveCalls _ _ _ _ _ primitive
    rw [← same, (callees d member).functionLookup] at unmapped
    exact nomatch unmapped

/--
**The lowering of a module refines its impure LCNF bodies (claim level 1).**

Let the checked program `program` be assembled from `certified` (`checkedProgramInput`), let every
declaration of the module `P` be a `ReadyCallee` of `functions` over the primitives
`primitives` with the partial applications at the arities of `P`, and let the typed primitive
calls of `primitives` refine over `functions` (`primitiveRuns`: each call of a name that
`functions` maps keeps the caller's local reads and is a `ClightCallRun` of the mapped function,
for instance a header-table extern over its header function, `Header.callsRefine_linkFunctions`).
Then:

* the typed calls of the model `closeCalls P primitives`, the closed calls of `P`, refine
  (`CallsRefine`): each keeps the caller's local reads and is a `ClightCallRun` of the lowered
  function of the called declaration whose result has the declaration's result type;
* for every declaration `d` of `P` with body `body` that `functions` maps to `function`, every
  terminating run of `body` in the model `closeCalls P primitives`, entered with arguments of the
  parameter types bound in the frame `Source.Model.enter state`, to `result` in `bodyState` is a
  `ClightCallRun` of `function` from `state` to `Source.Model.leave state bodyState` with
  `result`, which has the generated type of `d`'s result type.
-/
theorem lower_refines_of_callsRefine
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (outside :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → ∀ d ∈ P, d.name ≠ name)
    (primitiveRuns : CallsRefine program runtime projectionIds P functions primitives.call) :
    CallsRefine program runtime projectionIds P functions (primitives.closeCalls P).call ∧
      ∀ d ∈ P, ∀ body, d.value = .code body →
        ∀ function, functions d.name = some function →
          ∀ arguments state entryState result bodyState,
            ParametersTyped d.params.toList arguments →
            bindParams (Runtime.model (primitives.closeCalls P)) d.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Runtime.model (primitives.closeCalls P)) .empty entryState body
                (.returned result bodyState) →
            ClightCallRun program runtime projectionIds function (GeneratedValueType · d.type)
              arguments state (Source.Model.leave state bodyState) result := by
  have entriesCallees := fun d member => (callees d member).entriesCallee checkedProgramInput
  have entries := callsRefineEntries_of_entriesCallees outside primitiveRuns entriesCallees
  have refined :=
    CallsRefineWith.ofEntries (run := ClightCallRun program runtime projectionIds)
      (fun _ _ _ _ _ _ _ length filtered ran => ClightCallRun.allArguments length filtered ran)
      (fun d member _ mapped => (entriesCallees d member).parameters_length mapped) entries
  refine ⟨refined, ?_⟩
  intro d member body value function mapped arguments state entryState result bodyState typed
    bound execution
  have bodyBound :=
    (Source.bindParams_withCall
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (primitives.closeCalls P).call _ _ _).symm.trans bound
  exact ClightCallRun.allArguments (bindParams_length_eq_of_some bound)
    ((entriesCallees d member).parameters_length mapped)
    ((entriesCallees d member).bodyRefines (fun _ _ _ _ _ call => call) refined entries body value
      function mapped arguments state entryState result bodyState typed bodyBound execution)

/--
**The lowering of a module refines its impure LCNF bodies, when no primitive call answers a mapped
name (claim level 1).** `lower_refines_of_callsRefine` with the typed primitive calls refining
because no primitive call of `primitives` answers a name that `functions` maps to a Clight function
(`CallsRefine.of_eq_none`): under the premises of `lower_refines_of_callsRefine` with
`primitiveCalls` for `primitiveRuns`, the typed calls of `closeCalls P primitives` refine, and
every terminating run of the body of a declaration of `P` that `functions` maps, entered with
arguments of the parameter types, is a `ClightCallRun` of its function.
-/
theorem lower_refines
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (primitiveCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → functions name = none) :
    CallsRefine program runtime projectionIds P functions (primitives.closeCalls P).call ∧
      ∀ d ∈ P, ∀ body, d.value = .code body →
        ∀ function, functions d.name = some function →
          ∀ arguments state entryState result bodyState,
            ParametersTyped d.params.toList arguments →
            bindParams (Runtime.model (primitives.closeCalls P)) d.params.toList arguments
                (Source.Model.enter state) = some entryState →
            Exec (Runtime.model (primitives.closeCalls P)) .empty entryState body
                (.returned result bodyState) →
            ClightCallRun program runtime projectionIds function (GeneratedValueType · d.type)
              arguments state (Source.Model.leave state bodyState) result :=
  lower_refines_of_callsRefine checkedProgramInput callees
    (outside_of_eq_none callees primitiveCalls) (CallsRefine.of_eq_none primitiveCalls)

/--
**The closed calls of a module of certified bodies refine from the arguments that the C functions
take, when no primitive call answers a mapped name.** Under the premises of `lower_refines`, the
typed calls of `closeCalls P primitives` refine at `EntriesRun` of `ClightCallRun`
(`CallsRefineEntries`): `callsRefineEntries_of_entriesCallees` at the entries callees of the ready
callees, where no primitive call answers the name of a declaration of `P` because `functions` maps
it (`outside_of_eq_none`).
-/
theorem lower_refines_entries
    {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {P : List (Decl .impure)}
    {primitives : Runtime.Primitives} {functions : Name → Option Clight.Function}
    (checkedProgramInput : program.input = certified.program)
    (callees :
      ∀ d ∈ P,
        ReadyCallee certified program runtime projectionIds P
          (primitives.withPartialApply (GlobalInfo.ofDecls P)) functions d)
    (primitiveCalls :
      ∀ name arguments state finalState result,
        primitives.call name arguments state finalState result → functions name = none) :
    CallsRefineEntries program runtime projectionIds P functions (primitives.closeCalls P).call :=
  callsRefineEntries_of_entriesCallees (outside_of_eq_none callees primitiveCalls)
    (CallsRefine.of_eq_none primitiveCalls) fun d member =>
      (callees d member).entriesCallee checkedProgramInput

end CertiLean.CompCert.V318.Concrete.Runtime
