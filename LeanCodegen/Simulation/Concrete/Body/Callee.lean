/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Body.OnceReadLet
import LeanCodegen.Simulation.Concrete.Body.Ready
import LeanCodegen.Simulation.Concrete.Data.Unbox
import LeanCodegen.Simulation.Concrete.Body.Let
import LeanCodegen.Simulation.Concrete.Heap.Counted
import LeanCodegen.Simulation.Concrete.Heap.ScalarSet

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
* `unboxUInt32`: `LocatedRecursiveWith.unboxUInt32Let`;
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
a declaration of a module needs no hand-written simulation of its body.
`lower_refines_of_callsRefine`: when every declaration of a module is a `ReadyCallee` (a generated
callee with a certified body) and the typed primitive calls refine over the function map (for
instance the header-table externs over a map linked with their header functions,
`Header.callsRefine_linkFunctions`), the closed calls of the module refine (`CallsRefine`), and
every terminating run of the body of a declaration in the closed model is a `ClightCallRun` of its
lowered function. `lower_refines` is the case where no primitive call answers a name of the map.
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
theorem _root_.LeanCodegen.EmitC.ReturnTypeReadiness.CodeReady.alternative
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
`resolved` (`baseContext_eq`). For every call relation `R` contained in the closed calls of `P`
over `primitives` whose typed calls refine (`CallsRefine P functions R`), every body `code`
certified by `CalleeBodyReadyWith … false pointers cells` whose returns have the representation
of `returnType` (`ReturnTypeReadiness.CodeReady`) has a `FramedLocatedRecursive` simulation in
`callee.lowered` at `returnType` over the primitives with calls `R`, at every function and
execution continuation, entry locals, root world, `reserved` blocks, root memory, join environment
and source result, when:

* the table `pointers` with the source values `staticValue`, each a tagged scalar or a heap
  address, is placed in the root memory at `reserved` blocks in the root world
  (`StaticValues.Placed`) and every call of the name of an entry under `R` leaves the state
  unchanged and returns the value of the name (`reads`, as under `Primitives.withWarmCells` at
  `StaticValues.stored`);
* for every entry `(c, type, slot, cell)` of the table `cells` and source values `value`, the
  value of `c` has the IR type `type` (`valueTyped`), the cell is filled with it at the root of
  the frame for every initializer symbol of the program (`RootFrame.OnceFilled`, `filled`), and
  every call of `c` under `R` leaves the state unchanged and returns it (`onceReads`, as under
  `Primitives.withWarmCells`).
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
    (refined : CallsRefine program runtime projectionIds P functions R)
    {code : Code .impure}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    (ready :
      CalleeBodyReadyWith certified program runtime projectionIds P primitives functions callee
        false pointers cells code)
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
      (StaticValues.mk pointers staticValue).Placed program.input reserved rootAllocation
        rootMemory)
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
          finalState = state ∧ result = value entry.1) :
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
        LocatedRecursiveWith.unboxUInt32Let
          (primitives := { primitives with call := R }) certificate callee.functionNames
          ⟨boxingRefinement.box, boxingRefinement.unbox⟩ valueShape declarationType
          letPreserves_true ((nextRecursive returnsReady.letDecl_next).on _)
  | call call notTail parameterTypes variables resultType _ nextRecursive =>
      exact
        LocatedRecursiveWith.callLet refined call notTail
          (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ _ _ result _ => CallResultType.of_checkModule resultType result) trivial
          (nextRecursive returnsReady.letDecl_next)
  | externCall call notTail parameterTypes variables externCalls resultType _ nextRecursive =>
      exact
        LocatedRecursiveWith.externCallLet refined call notTail
          (CallParameterTypes.of_checkModule parameterTypes)
          (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.argumentTypes
            variables)
          (fun _ _ _ _ called _ =>
            CallResultType.of_checkExtern resultType externCalls (closed _ _ _ _ _ called))
          trivial (nextRecursive returnsReady.letDecl_next)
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
      parameters identifierResolution notLocal _ nextRecursive =>
      exact FramedLocatedRecursive.of_onTrue <|
        LocatedRecursiveWith.groundReadLet (statics := ⟨pointers, staticValue⟩) valueShape
          objectType notCurrent infoRequired callMode referenceMode parameters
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

end CalleeBodyReadyWith

/--
**The framed simulation of a certified body that reads ground statics.**

`CalleeBodyReadyWith.framedLocatedRecursive` at no once cell (`CalleeBodyReadyAt`): every body
certified by `CalleeBodyReadyAt … false pointers` has a `FramedLocatedRecursive` simulation in
`callee.lowered` when the table `pointers` with the values `staticValue` is placed at the root
(`StaticValues.Placed`) and every call of the name of an entry under `R` returns its value
(`reads`).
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
      (StaticValues.mk pointers staticValue).Placed program.input reserved rootAllocation
        rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        R entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1) :
    FramedLocatedRecursive program runtime { primitives with call := R } projectionIds
      callee.directContext callee.lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory returnType sourceJoins sourceResult code :=
  CalleeBodyReadyWith.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined
    ready returnsReady placed reads (value := staticValue)
    (fun _ member => nomatch member) (fun member => nomatch member)
    (fun _ member => nomatch member)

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
  CalleeBodyReadyAt.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined ready
    returnsReady (staticValue := fun _ => .tagged 0) (StaticValues.placed_nil _ _ _ _ _)
    fun _ member => nomatch member

/--
**A module callee from a certified body.**

The generated callee `callee` of a declaration of the module `P`, in the checked program
`program` assembled from `certified` (`checkedProgramInput`) and emitted in the context of the
function section `resolved` (`baseContext_eq`), whose Clight function `functions` maps its name
to (`functionLookup`), is a `ModuleCallee` when its body is certified (`CalleeBodyReady`): the
framed simulation of the body under every call relation of the closed calls of `P` whose typed
calls refine is `CalleeBodyReady.framedLocatedRecursive`, at the declaration's result type, whose
representation every return of the body has (`GeneratedCallee.returnTypesReady`).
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
        callee.code) :
    ModuleCallee program runtime projectionIds P primitives functions callee.declaration where
  callee := callee
  declaration_eq := rfl
  functionLookup := functionLookup
  recursive _ closed refined _ _ _ _ _ _ :=
    ready.framedLocatedRecursive checkedProgramInput baseContext_eq closed refined
      callee.returnTypesReady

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
  have bodies :=
    bodiesRefine_of_moduleCallees fun d member =>
      have ready := callees d member
      ready.declaration_eq ▸
        ModuleCallee.ofReady ready.callee checkedProgramInput ready.baseContext_eq
          (by rw [ready.declaration_eq]; exact ready.functionLookup) ready.ready
  have refined := callsRefine_closeCalls primitiveRuns bodies
  refine ⟨refined, ?_⟩
  intro d member body value function mapped arguments state entryState result bodyState typed
    bound execution
  exact bodies (primitives.closeCalls P).call (fun _ _ _ _ _ call => call) refined d member body
    value function mapped arguments state entryState result bodyState typed
    ((Source.bindParams_withCall
      (rt := Runtime.model (primitives.withPartialApply (GlobalInfo.ofDecls P)))
      (primitives.closeCalls P).call _ _ _).symm.trans bound)
    execution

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
    (CallsRefine.of_eq_none primitiveCalls)

end LeanCodegen.CompCert.V318.Concrete.Runtime
