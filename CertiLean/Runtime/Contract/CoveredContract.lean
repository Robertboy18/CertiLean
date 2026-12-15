/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.CoveredRun
import CertiLean.Runtime.Contract.Counted
import CertiLean.Simulation.Concrete.Jump.Check
import CertiLean.Simulation.Concrete.Body.CoveredCheck
import CertiLean.Simulation.Concrete.Body.RunValidate

/-!
# Covered runs after contract calls

`CoveredContractReady … extra headroom owned code`: a body that begins with calls of contract
primitives with a scalar result, each refined under the counts, the covered fact and a further
invariant `extra` (the tie of the contracts), `let`s of `Nat` literals below `UInt32.size`,
constructors whose fields are owned locals, calls of counted declarations of the module whose
runs keep `extra`, releases of owned locals and `cases` on a byte whose arms are again such
bodies, and goes on with a covered run
(`CoveredRunReady`), whose nonpersistent `dec` runs at every count.

* `CoveredContractReady.countedReturnRecursiveWith`: its counted simulation at the counts, the
  covered fact and `extra`, for every `extra` that the setup of a call and the write of a local
  keep.
* `CoveredContractReady.countedReturnRecursive_mpzTied`: the same at the tie of a framed ghost.
* `GeneratedCallee.coveredContractBodyRecursive` and `GeneratedCallee.coveredContractCallReturn`:
  the body simulation and the call of a generated callee with such a body, from the tie at its
  entry state.
* `ContractLet`: the facts of a contract call `let`, for a call of the module or a standard extern.
* `checkCoveredContract` and `checkCoveredContract_sound`: a Boolean check of such a body, sound
  for `CoveredContractReady` at the tie when the check of the covered run is sound and the check
  of a contract call gives a `ContractLet`; `JoinBodyReady.naturalValue` checks a literal `let`.
* `Source.Model.Prim.comparison_keeps`: the `Nat` and `Int` comparisons and the narrow `toNat`
  conversions keep the state and return no heap reference (the purity premise of a contract
  call), and `comparisonCall_pure` for any primitives whose calls are the source model's.
-/

namespace CertiLean.Source.Model

open Lean

/-- A `Nat` or `Int` comparison keeps the state and returns a `Bool` value, and a `toNat`
conversion of `UInt8`, `UInt16` or `UInt32` keeps the state and returns a tagged `Nat` (neither
is a heap reference). -/
theorem Prim.comparison_keeps {name : Name}
    (comparison : name ∈ [``Nat.decEq, ``Nat.decLt, ``Nat.decLe, ``Int.decEq, ``Int.decLt,
      ``Int.decLe, ``UInt8.toNat, ``UInt16.toNat, ``UInt32.toNat])
    {arguments : List CertiLean.Runtime.Value} {state finalState : CertiLean.Runtime.State}
    {result : CertiLean.Runtime.Value}
    (call : Prim name arguments state finalState result) :
    finalState = state ∧ ∀ address, result ≠ .heap address := by
  induction call with
  | natDecEq | natDecLt | natDecLe | intDecEq | intDecLt | intDecLe =>
      exact ⟨rfl, by intro _ h; simp [boolVal] at h⟩
  | uintToNat | uintOfNat | intOfInt | uintOfBitVec =>
      exact ⟨rfl, by intro _ h; cases h⟩
  | intArith =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at comparison
      rcases comparison with h | h | h | h | h | h | h | h | h <;>
        exact absurd h.symm (IntOp.name_ne (by decide +kernel))
  | row found =>
      exact absurd (rowCall?_mem found) (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at comparison
        rcases comparison with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide +kernel)
  | cAlias named ne _ _ =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at comparison
      rcases comparison with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (subst named; exact absurd (by decide +kernel) ne)
  | _ => simp at comparison

end CertiLean.Source.Model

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

/-- A `let y := f xs; next` of the generated function `caller` in the direct context
`directContext`, of a callee `f` with the `CallLetTarget` `target`, whose emission lowers to the
call of `target.function` (`callLowering`, as `CallLet.lowering_setup` and
`ExternCallLet.lowering_setup` give it), not a self tail call, on the locals `ids`, with the
parameter types of every declaration of `P` named `f`, whose calls in `primitives` return values
of the `let`'s type at the result types of `P` (`resultTyped`), keep the state and return no heap
reference (`pure`). -/
structure ContractLet (program : CheckedProgram) (directContext : Direct.Context)
    (caller : Clight.Function) (functions : Name → Option Clight.Function)
    (P : List (Decl .impure)) (primitives : Runtime.Primitives) (declaration : LetDecl .impure)
    (next : Code .impure) : Type where
  /-- The locals of the arguments. -/
  ids : List FVarId
  /-- The callee of the call. -/
  target : CallLetTarget program directContext caller functions declaration
  /-- The emission and lowering of the `let` are the call of `target.function`. -/
  callLowering :
    ∀ {loweringState argumentState : ToClight.State}
      (destination : LetLocal directContext LP64ClightContext.context loweringState declaration)
      {surfaceArguments : List Surface.Expr} {setup : List Clight.Statement}
      {clightArguments : List Clight.Expr},
      target.arguments.toList.mapM (Direct.emitArg directContext) = .ok surfaceArguments →
      surfaceArguments.length = target.function.parameters.length →
      (ToClight.lowerExprList LP64ClightContext.context surfaceArguments).run loweringState =
        .ok ((setup, clightArguments), argumentState) →
      ∀ fresh :
        ToClight.FreshTemporaryCertificate LP64ClightContext.context argumentState
          target.function.returnType,
        ∃ surfaceFunction surfaceResult,
          Direct.emitLet directContext declaration =
              .ok [projectionSurfaceStatement destination surfaceFunction
                surfaceArguments surfaceResult] ∧
            (ToClight.lowerStatement LP64ClightContext.context
                (projectionSurfaceStatement destination surfaceFunction
                  surfaceArguments surfaceResult)).run loweringState =
              .ok
                (.sequence
                  (.sequence (Clight.Statement.makeSeq setup)
                    (.call (some fresh.identifier)
                      (.variable target.identifier
                        (ClightSemantics.functionType target.function))
                      clightArguments))
                  (.assign (ToClight.localExpr destination.generatedLocal.binding)
                    (.tempVariable fresh.identifier target.function.returnType)),
                  fresh.finalState)
  /-- The `let` is not a self tail call. -/
  notTail : Direct.isTailCall directContext (.let declaration next) = false
  /-- The arguments are the locals `ids`. -/
  arguments_eq : target.arguments.toList = ids.map fun id => .fvar id
  /-- The arguments have the parameter types of the declarations of `P` named `f`. -/
  parameterTypes :
    ∀ d ∈ P, d.name = target.name →
      CallParameterTypes directContext target.arguments.toList d.params.toList
  /-- The results of the calls at the result types of `P` have the `let`'s type. -/
  resultTyped :
    ∀ arguments state finalState result,
      primitives.call target.name arguments state finalState result →
        ModuleResultTyped P target.name result → GeneratedValueType result declaration.type
  /-- The calls keep the state and return no heap reference. -/
  pure :
    ∀ arguments state finalState result,
      primitives.call target.name arguments state finalState result →
        finalState = state ∧ ∀ address, result ≠ .heap address

/-- A body that begins with contract calls, module calls and constructors and goes on with a
covered run. -/
inductive CoveredContractReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat)
    (P : List (Decl .impure))
    (functions : Name → Option Clight.Function)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) :
    Nat → List FVarId → Code .impure → Prop where
  /-- A covered run. -/
  | covered {headroom : Nat} {owned : List FVarId} {code : Code .impure}
      (ready :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom owned code) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned code
  /-- `let y := f xs; next` of a contract primitive `f` whose results hold no heap reference
  (`ContractLet`), whose calls refine under the counts, the covered fact and `extra`. -/
  | contractLet {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure}
      (calls :
        CallsRefineAt (WithCounts headroom fun allocation state memory =>
            CoveredFact frame owned state ∧ extra allocation state memory)
          program runtime projectionIds P functions primitives.call)
      (call : ContractLet program directContext caller functions P primitives declaration next)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredContractReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions extra headroom
          (declaration.fvarId :: owned) next) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.let declaration next)
  /-- `let y := n; next` of a `Nat` literal `n` below `UInt32.size` with an object type (the C
  code calls `lean_unsigned_to_nat`), when the literal step of the primitives is the concrete
  relation: `y` is an owned local of `next` and holds a tagged scalar. -/
  | natural {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : Nat} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredContractReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions extra headroom
          (declaration.fvarId :: owned) next) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.let declaration next)
  /-- A nonpersistent `dec x 1 c false none` of an owned local `x`, emitted as `lean_dec(x)` or
  `lean_dec_ref(x)`: the rest of the body runs on the other owned locals `kept`. -/
  | decCall {headroom : Nat} {owned kept : List FVarId} {objectId : FVarId} {check : Bool}
      {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (reorder : owned.Perm (objectId :: kept))
      (nextReady :
        CoveredContractReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions extra headroom kept next) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.dec objectId 1 check false none next)
  /-- `cases x` on a local `x` of type `UInt8` lowered to a C `if`, whose alternatives emit no
  join points and are ready on the same owned locals at the same headroom. -/
  | scalarIf {headroom : Nat} {owned : List FVarId} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = false)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredContractReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom P functions extra headroom owned
            alternative.getCode) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `cases x` on a `uint8_t` local `x` that takes the general switch route, whose alternatives
  emit no join points and are ready on the same owned locals at the same headroom. -/
  | scalarSwitch {headroom : Nat} {owned : List FVarId} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = true)
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredContractReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom P functions extra headroom owned
            alternative.getCode) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `let y := ctor xs; next` of a constructor with an object, `usize` or scalar field whose
  arguments are owned locals `xs` of object types, moved into the new object: `y` and the other
  owned locals `kept`, none named as `y`, are the owned locals of `next`, and the count `1` of
  the new object has room for increments by `headroom` (`room`). -/
  | constructor {headroom : Nat} {owned consumed kept : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure} {info : CtorInfo}
      {arguments : Array (Arg .impure)} {functionDeclaration : Decl .impure}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (argumentsShape : arguments.toList = consumed.map .fvar)
      (objectTypes :
        ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (reorder : owned.Perm (consumed ++ kept))
      (room : 1 + headroom < 2 ^ 31)
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredContractReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions extra headroom
          (declaration.fvarId :: kept) next) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra headroom owned
        (.let declaration next)
  /-- `let y := f xs` of a counted declaration `f` of `signatures` on owned locals `xs` (`ids`)
  of the types of the parameters of `f` (`parameterTypes`),
  whose owned positions are the locals `consumed`, whose calls by `primitives.call` from the
  covered fact are counted runs of the generated function that keep `extra` (`calls`): `y` and
  the other owned locals `kept`, none named as `y`, are the owned locals of `next`, with room for
  `headroom` after the cost of `f`. -/
  | moduleCall {headroom : Nat} {owned consumed kept : List FVarId}
      {declaration : LetDecl .impure} {next : Code .impure}
      {signature : CountedSignature certified program runtime} {ids : List FVarId}
      (callLet :
        CallLet program directContext caller (CountedSignature.functions signatures) declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (signature_eq : signatures callLet.name = some signature)
      (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (parameterTypes :
        CallParameterTypes directContext callLet.arguments.toList
          signature.callee.declaration.params.toList)
      (consumed_eq :
        CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
      (ownedIds : ∀ id ∈ ids, id ∈ owned)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (calls :
        ∀ {sourceState evaluatedState : CertiLean.Runtime.State}
          {values : List CertiLean.Runtime.Value} {result : CertiLean.Runtime.Value},
          CoveredFact frame owned sourceState →
          SourceStateTyped directContext sourceState →
          EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
          primitives.call callLet.name values sourceState evaluatedState result →
          (∀ fvarId, evaluatedState.read fvarId = sourceState.read fvarId) ∧
            CountedClightCallRunAbove (fun _ _ _ => True) extra program runtime projectionIds
              callLet.function (fun value => GeneratedValueType value declaration.type)
              (headroom + signature.cost) headroom values sourceState evaluatedState result)
      (nextReady :
        CoveredContractReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions extra headroom
          (declaration.fvarId :: kept) next) :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom P functions extra
        (headroom + signature.cost) owned (.let declaration next)

variable {certified :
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

/-- Soundness of `CoveredContractReady`: a counted simulation from `headroom`, with
`1 + headroom < 2 ^ 31` (`bounded`), to `finalHeadroom` at the covered fact and the further entry
premise `extra`, for every program of `certified`, when `extra` is kept by the setup of a call
(`extraPreserve`), by the write of a source local with the assignment of a local block
(`extraKeeps`), by count writes (`extraDecrement`) and by releases (`extraRelease`): a covered run
is `CoveredRunReady.countedReturnRecursive` with `extra` added, a contract call is
`countedCallLetRecursiveWith_of_lowering`, whose callee runs from the covered fact and `extra` at
the caller's state and keeps `extra`, and a `Nat` literal is
`countedNaturalLetRecursiveWith`, a release is `countedDecCallRecursiveWith`, a `cases` is
`scalarIfSimulation` or `scalarSwitchSimulation`, which enter the selected arm at the same world,
memory and source state, and a constructor is `countedReferenceConstructorLetRecursiveWith`, whose
fields, owned locals of object types, are tagged or present objects
(`OwnedLocalsCovered.allocateConstructor`, `ChildrenPresent.allocateConstructor`), with `extra`
kept by `TieKeeps.allocateConstructor`. A call of a counted declaration is
`countedCallLetRecursiveWith_of_lowering` at the callee's run, which keeps `extra`, with the
covered fact after the call by `OwnedLocalsCovered.call_frame` under the contract of the calls
(`runs.contract`). -/
theorem CoveredContractReady.countedReturnRecursiveWith
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    (extraPreserve : KeepsPreserveTarget extra)
    (extraKeeps : TieKeeps projectionIds extra)
    (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom P functions extra headroom
        owned code)
    (bounded : 1 + headroom < 2 ^ 31) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code
      (entryPremises := [CountsReady headroom,
        fun _ sourceState _ => CoveredFact frame owned sourceState, extra]) := by
  induction ready generalizing executionContinuation with
  | covered ready =>
      exact LocatedRecursiveWith.append_entryPremises [extra]
        (CoveredRunReady.countedReturnRecursive checkedProgramInput directTarget functionNames
          compatibility runs ready bounded)
  | @contractLet _ owned declaration next calls call fresh _ nextRecursive =>
      exact LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering extraPreserve
        (by
          intro _ _ _ _ _ _ _ outcome kept
          exact extraKeeps.write kept outcome.finalRelation outcome.destinationLookup
            outcome.assignment)
        (above := fun _ _ _ => True) (fun _ _ => trivial) call.target
        call.notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables call.target.argumentTypes
          (by
            intro argument member erased
            rw [call.arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        call.callLowering
        (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
          obtain ⟨reads, run⟩ :=
            calls call.target.name values sourceState evaluatedState result
              (CallParameterTypes.typedCall (calls := primitives.call) call.parameterTypes
                sourceTyped evaluation called)
              call.target.function call.target.functionLookup
          refine ⟨reads, ?_⟩
          intro reserved allocation memory argumentValues caller callerLocals callerTemps
            continuation temporary _ related counts extraHolds valid argumentsRelated casted
          obtain ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
              finalRelated, ⟨finalCounts, _, finalExtra⟩, valueRelated, typed⟩ :=
            run reserved allocation memory argumentValues caller callerLocals callerTemps
              continuation temporary related ⟨counts, holds, extraHolds⟩ valid argumentsRelated
              casted
          exact ⟨resultValue, finalMemory, finalAllocation, traces, steps, extension, preserved,
            finalRelated, finalCounts, finalExtra, valueRelated,
            call.resultTyped _ _ _ _ called typed⟩)
        (fun {sourceState evaluatedState value} holds _ evaluation => by
          rw [call.target.value_eq] at evaluation
          obtain ⟨_, _, called⟩ := CertiLean.Source.evalLet_fap_inv evaluation
          obtain ⟨rfl, unheaped⟩ := call.pure _ _ _ _ called
          exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
        (nextRecursive bounded)
  | natural directContext_eq literalHeader literalRefinement valueShape range objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursiveWith (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              naturalLet_unheaped literalRefinement valueShape range evaluation
            exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (fun located edge kept =>
            extraKeeps.write
              (extraPreserve located.entry.invariant.state.runtime
                edge.execution.targetExecution.allocationExtension
                edge.execution.targetExecution.callPreservation kept)
              edge.execution.targetExecution.finalRelation
              edge.execution.targetExecution.destinationLookup
              edge.execution.targetExecution.assignment.assignResult)
          (nextRecursive bounded)
  | @decCall _ _ kept _ _ _ includes decrementRefinement header reorder _ nextRecursive =>
      exact LocatedEntryRelation.countedDecCallRecursiveWith (certified := certified) includes
        decrementRefinement checkedProgramInput header functionNames
        (fact := CoveredFact frame _) (nextFact := CoveredFact frame kept)
        (fun holds =>
          DecrementReady.of_cascadeHeap holds.1 (reorder.symm.mem_iff.mp List.mem_cons_self)
            holds.2.1 holds.2.2)
        (fun holds read step => holds.decrement reorder read step)
        extraDecrement extraRelease extraPreserve (fun freed => nomatch freed)
        (nextRecursive bounded)
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame execution
      obtain ⟨_, _, _, shape⟩ := OptimizedIfAlternatives.of_route route
      exact LocatedEntryRelation.scalarIfSimulation shape compatibility discriminantType
        joinPoints located sourceTyped execution fun alternative member _ armLocated
          armExecution =>
          armsRecursive alternative member bounded reservedValid rootAvoids rootBelow
            localsUnreserved
            armLocated counts holds extraHolds sourceTyped rootExtension rootFrame armExecution
  | scalarSwitch route discriminantLookup uint8 joinPoints _ armsRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame sourceExecution
      exact
        LocatedEntryRelation.scalarSwitchSimulation
          (functionEntry := Clight1FunctionEntry program runtime)
          (executionContinuation := executionContinuation)
          located route discriminantLookup uint8 sourceTyped sourceExecution
          (by
            intro armLoweringState armContinuation armTail tag armCode selection
              armJoins armLocated armExecution armReturn
            obtain ⟨alternative, membership, code_eq⟩ := selectAlt?_mem selection
            subst code_eq
            have armTail_eq : armTail = [] := by
              obtain ⟨surfaceJoins, initialState, finalState, emission, lowering⟩ := armJoins
              have surfaceJoins_eq : surfaceJoins = [] :=
                Except.ok.inj (emission.symm.trans (joinPoints alternative membership))
              subst surfaceJoins_eq
              rw [ToClight.lowerStatements] at lowering
              exact
                (congrArg Prod.fst
                  (Except.ok.inj
                    (show Except.ok ([], initialState) = _ from lowering))).symm
            subst armTail_eq
            have arm := armsRecursive alternative membership
              (executionContinuation := armContinuation)
            rw [armReturn] at arm
            exact arm bounded reservedValid rootAvoids rootBelow localsUnreserved armLocated counts
              holds extraHolds sourceTyped rootExtension rootFrame armExecution)
  | @constructor _ owned consumed kept declaration next info arguments functionDeclaration
      includes directContext_eq setterHeader valueShape reference argumentsShape objectTypes
      reorder room fresh _ nextRecursive =>
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame execution
      have present : ∀ id ∈ consumed, ∀ value, sourceState.read id = some value →
          CertiLean.Source.Ownership.Invariant.PresentValue sourceState value := by
        intro id member value read
        obtain ⟨type, lookup, typed⟩ := sourceTyped read
        obtain ⟨type', lookup', objectType⟩ := objectTypes id member
        cases Option.some.inj (lookup.symm.trans lookup')
        cases typed with
        | tagged => trivial
        | heap address =>
            have entry : CertiLean.Source.Ownership.Invariant.Entry
                (owned.filterMap sourceState.read ++ frame) sourceState sourceState := holds.1
            exact entry.live address (List.mem_append_left _ (List.mem_filterMap.mpr
              ⟨id, reorder.symm.mem_iff.mp (List.mem_append_left _ member), read⟩))
        | scalar scalar =>
            rw [CertiLean.Runtime.Scalar.isObjectType_impureType] at objectType
            cases objectType
      exact
        LocatedEntryRelation.countedReferenceConstructorLetRecursiveWith (certified := certified)
          (functionDeclaration := functionDeclaration) includes checkedProgramInput
          directContext_eq functionNames setterHeader valueShape reference room
          (fact := fun state => CoveredFact frame owned state ∧ ∀ id ∈ consumed, ∀ value,
            state.read id = some value →
              CertiLean.Source.Ownership.Invariant.PresentValue state value)
          (nextFact := CoveredFact frame (declaration.fvarId :: kept))
          (fun {state evaluatedState value} holds _ evaluation => by
            rw [valueShape] at evaluation
            obtain ⟨values, evaluatedArguments, allocation⟩ :=
              (EvalLet.constructor_iff _ _ _ _ _ _ _).mp evaluation
            rw [argumentsShape] at evaluatedArguments
            have allocated :=
              CertiLean.Runtime.ConstructorAllocation.allocate_of_reference reference allocation
            have stateEq := (congrArg Prod.fst allocated).symm
            have valueEq := (congrArg Prod.snd allocated).symm
            subst stateEq valueEq
            have fields := EvalArgs.filterMap_read evaluatedArguments
            subst fields
            exact ⟨(holds.1.1.perm reorder).allocateConstructor holds.1.2.1 info fresh,
              (holds.1.2.1.allocateConstructor
                (fun field member => by
                  obtain ⟨id, idMember, idRead⟩ := List.mem_filterMap.mp member
                  exact holds.2 id idMember field idRead) info).write _ _,
              (holds.1.2.2.allocateConstructor info _).write _ _⟩)
          (fun allocated extension frames ⟨_, relation⟩ holds => by
            obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp allocated
            exact extraKeeps.allocateConstructor holds relation extension
              fun address object found => (frames address object found).2)
          (nextRecursive bounded) reservedValid rootAvoids rootBelow localsUnreserved located counts
          ⟨holds, present⟩ extraHolds sourceTyped rootExtension rootFrame execution
  | @moduleCall headroom owned consumed kept declaration next signature ids callLet notTail
      signature_eq arguments_eq parameterTypes consumed_eq ownedIds reorder fresh calls _
      nextRecursive =>
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps
        allocation targetMemory sourceState located counts holds extraHolds sourceTyped
        rootExtension rootFrame execution
      exact LocatedEntryRelation.countedCallLetRecursiveWith_of_lowering extraPreserve
        (fact := fun state =>
          CoveredFact frame owned state ∧ SourceStateTyped directContext state)
        (by
          intro _ _ _ _ _ _ _ outcome kept
          exact extraKeeps.write kept outcome.finalRelation outcome.destinationLookup
            outcome.assignment)
        (above := fun _ _ _ => True) (fun _ _ => trivial) callLet.toCallLetTarget notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables callLet.argumentTypes
          (by
            intro argument member erased
            rw [arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        (by
          intro _ _ destination _ _ _ argumentsEmission argumentsLength argumentsLowering fresh
          exact ⟨_, _, callLet.lowering_setup destination argumentsEmission argumentsLength
            argumentsLowering fresh⟩)
        (fun holds typed evaluation called => calls holds.1 typed evaluation called)
        (fun {sourceState evaluatedState value} holds fits evaluation => by
          rw [callLet.value_eq] at evaluation
          obtain ⟨values, argumentsEvaluation, called⟩ :=
            CertiLean.Source.evalLet_fap_inv evaluation
          have boxedArguments :
              CertiLean.Runtime.ObjectArgumentsBoxed
                (signatureObjects signatures callLet.name).1 values := by
            rw [signatureObjects_of_eq signature_eq]
            refine CallParameterTypes.objectArgumentsBoxed
              (SourceStateTyped.objectLocalsBoxed holds.2 (owned := ids)) parameterTypes ?_
              argumentsEvaluation
            intro id member
            rw [arguments_eq] at member
            obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
            cases same
            exact otherMember
          rw [arguments_eq] at argumentsEvaluation
          obtain ⟨ownedValues, allocated⟩ :=
            coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) holds.1
              argumentsEvaluation
          obtain ⟨covered, children, cascade, -⟩ :=
            (holds.1.1.perm reorder).call_frame runs.contract flags_eq holds.1.2 fits ownedValues
              allocated boxedArguments bounded called fresh
          exact ⟨covered, children, cascade⟩)
        (nextRecursive (by omega)) reservedValid rootAvoids rootBelow localsUnreserved located
        counts ⟨holds, sourceTyped⟩ extraHolds sourceTyped rootExtension rootFrame execution

/-- `CoveredContractReady.countedReturnRecursiveWith` at the tie `MpzTied ghost entry` of a framed
ghost, which the setup of a call keeps (`MpzGhost.Framed.keepsPreserveTarget`), the write of a
source local with the assignment of a local block keeps (`MpzGhost.Framed.keeps`), and count
writes and releases keep (`MpzGhost.Framed.keepsDecrement`, `MpzGhost.Framed.keepsRelease`). -/
theorem CoveredContractReady.countedReturnRecursive_mpzTied
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredContractReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom P functions
        (MpzTied ghost entry) headroom owned code)
    (bounded : 1 + headroom < 2 ^ 31) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives projectionIds
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code
      (entryPremises := [CountsReady headroom,
        fun _ sourceState _ => CoveredFact frame owned sourceState, MpzTied ghost entry]) :=
  ready.countedReturnRecursiveWith checkedProgramInput directTarget functionNames compatibility
    runs (framed.keepsPreserveTarget entry) (framed.keeps projectionIds entry)
    (framed.keepsDecrement entry) (framed.keepsRelease entry) bounded

/-- A body of a generated callee that `CoveredContractReady` covers at the tie of a framed ghost
is a body simulation (`GeneratedCallee.BodyRecursiveWith`) entered at `CountsReady headroom` and
the tie, and at the covered fact, whose returns end at `CountsReady finalHeadroom`
(`CoveredContractReady.countedReturnRecursive_mpzTied` with the tie moved next to the counts). -/
theorem GeneratedCallee.coveredContractBodyRecursive
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredContractReady certified program runtime projectionIds primitives
        callee.directContext callee.declaration.type callee.lowered.function signatures frame
        finalHeadroom P functions (MpzTied ghost entry) headroom owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {result : CertiLean.Runtime.Value} {bodyState : CertiLean.Runtime.State} :
    callee.BodyRecursiveWith projectionIds primitives (WithCounts headroom (MpzTied ghost entry))
      (CoveredFact frame owned)
      (fun entryLocals rootAllocation =>
        CountedResultRelation program runtime primitives projectionIds
          (ClightSemantics.Continuation.stop (model := clightModel program runtime)).callContinuation
          entryLocals rootAllocation finalHeadroom)
      result bodyState := by
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  intro entryLocals _ rootAllocation reserved rootMemory valid avoids below unreserved
    _ _ _ _ _ located entryReady entryFact
  exact CoveredContractReady.countedReturnRecursive_mpzTied (executionContinuation := .stop)
    (sourceJoins := JoinEnv.empty) (sourceResult := .returned result bodyState)
    framed entry checkedProgramInput directTarget callee.functionNames compatibility runs ready
    bounded valid avoids below unreserved located entryReady.1 entryFact entryReady.2

/-- The call of a generated callee whose body `CoveredContractReady` covers at the tie of a framed
ghost, entered at the covered fact, with `1 + headroom < 2 ^ 31` (`bounded`): from every caller
frame at `CountsReady headroom` whose
extensions tie the entry state (`tied`), the call with continuation `stop` returns in a world at
`CountsReady finalHeadroom` with the value related to `result`
(`GeneratedCallee.returning_of_bodyRecursiveWith` at `coveredContractBodyRecursive`). -/
theorem GeneratedCallee.coveredContractCallReturn
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {ghost : MpzGhost} (framed : ghost.Framed) (entry : BlockAllocation)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredContractReady certified program runtime projectionIds primitives
        callee.directContext callee.declaration.type callee.lowered.function signatures frame
        finalHeadroom P functions (MpzTied ghost entry) headroom owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    ∀ (reserved : Block → Prop) (allocation : BlockAllocation) (memory : Memory.State)
      (argumentValues : List Value),
      AllocationStateRelation projectionIds reserved allocation state memory →
      CountsReady headroom allocation state memory →
      (∀ entryAllocation entryMemory, allocation.Extends entryAllocation →
        memory.PreservesExistingBlocks entryMemory →
          MpzTied ghost entry entryAllocation entryState entryMemory) →
      (∀ block, reserved block → memory.validBlock block) →
      allocation.ArgumentsRelation arguments argumentValues →
      ArgumentsCasted program runtime memory (callee.lowered.function.parameters.map Prod.snd)
        argumentValues →
      ∃ resultValue finalMemory finalAllocation traces,
        ClightSemantics.Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
          (.calling (.internal callee.lowered.function) argumentValues .stop memory) traces
          (.returning resultValue .stop finalMemory) ∧
        allocation.Extends finalAllocation ∧
        memory.PreservesReservedBlocks reserved finalMemory ∧
        AllocationStateRelation projectionIds reserved finalAllocation
          (Source.Model.leave state bodyState) finalMemory ∧
        CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState)
          finalMemory ∧
        finalAllocation.ValueRelation result resultValue ∧
        GeneratedValueType result callee.declaration.type := by
  intro reserved allocation memory argumentValues relation counts tied valid related casted
  exact callee.returning_of_bodyRecursiveWith
    (final := fun finalAllocation finalMemory =>
      CountsReady finalHeadroom finalAllocation (Source.Model.leave state bodyState) finalMemory)
    (callee.coveredContractBodyRecursive checkedProgramInput baseContext_eq runs framed entry
      ready bounded)
    (fun _ _ target resultRelated => by
      cases target with
      | returning resultValue returnContinuation finalMemory =>
          obtain ⟨rfl, finalAllocation, extension, finalRelation, finalCounts, valueRelated⟩ :=
            resultRelated
          exact
            ⟨resultValue, finalMemory, finalAllocation, rfl, extension, finalRelation,
              fun address object lookup => finalCounts address object lookup, valueRelated⟩
      | _ => cases resultRelated)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    entryFact execution reserved allocation memory argumentValues relation
    (fun entryAllocation entryMemory extension preservation =>
      ⟨counts.of_bindParams relation bound extension preservation,
        tied entryAllocation entryMemory extension preservation⟩)
    valid (related.nonvoid (bindParams_length_eq_of_some bound) callee.parameters_length casted)
    casted

/-- The check of a body that begins with call lets that `contract` accepts, `let`s of `Nat`
literals below `UInt32.size` with an object type (`JoinBodyReady.naturalValue`), each on a local
not among the owned locals, constructors with a field whose arguments are owned locals of
object types (`consumeOwned`) on a local not among the others, nonpersistent
`dec x 1 c false none` of an owned local (`consumeOwned`) and `cases` on a `UInt8` local (of a
type that emits to `uint8_t` on the `switch` route) in the direct context `context` whose
alternatives emit no join points and pass the check on the same owned locals, with at most `fuel`
nested nodes, and goes on with a body that `covered` accepts. -/
def checkCoveredContract (context : Direct.Context)
    (contract : LetDecl .impure → Code .impure → Bool)
    (covered : List FVarId → Code .impure → Bool) : Nat → List FVarId → Code .impure → Bool
  | fuel + 1, owned, .let declaration next =>
      ((contract declaration next || JoinBodyReady.naturalValue declaration) &&
          owned.all (fun other => other.name != declaration.fvarId.name) &&
          checkCoveredContract context contract covered fuel (declaration.fvarId :: owned)
            next) ||
        (match declaration.value with
          | .ctor info arguments =>
              !(info.size = 0 && info.usize = 0 && info.ssize = 0) &&
                match OwnedLocals.ofArguments arguments.toList with
                | some ids =>
                    ids.all (fun id =>
                        match context.localType id with
                        | some type => Direct.isObjectType type
                        | none => false) &&
                      match CertiLean.Runtime.consumeOwned ids owned with
                      | some kept =>
                          kept.all (fun other => other.name != declaration.fvarId.name) &&
                            checkCoveredContract context contract covered fuel
                              (declaration.fvarId :: kept) next
                      | none => false
                | none => false
          | _ => false) ||
        covered owned (.let declaration next)
  | fuel + 1, owned, .dec objectId count check persistent objects next =>
      (!persistent && count == 1 && objects.isNone &&
          match CertiLean.Runtime.consumeOwned [objectId] owned with
          | some kept => checkCoveredContract context contract covered fuel kept next
          | none => false) ||
        covered owned (.dec objectId count check persistent objects next)
  | fuel + 1, owned, .cases (.mk typeName resultType discriminant ⟨alternatives⟩) =>
      ((match context.localType discriminant with
          | some type =>
              match SemanticBridge.caseAlternativesUseSwitch alternatives with
              | true =>
                  match Direct.ofImpureType? type with
                  | some .uint8 => true
                  | _ => false
              | false => isConstType ``UInt8 type
          | none => false) &&
          alternatives.all fun alternative =>
            (match Direct.emitJoinPoints context alternative.getCode with
              | .ok [] => true
              | _ => false) &&
              checkCoveredContract context contract covered fuel owned alternative.getCode) ||
        covered owned (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  | _, owned, code => covered owned code

/-- Soundness of `checkCoveredContract`: a body with ready return types that it accepts in the
direct context is `CoveredContractReady` at the tie of a ghost, when `covered` is sound for
`CoveredRunReady` at every body with ready return types (`coveredSound`), the calls refine under
the counts, the covered fact and the tie (`calls`), every `let` that `contract` accepts is a
`ContractLet` (`contractLet`), the function declaration of the direct context, the literal steps
and the literal header certificate (`literals`) are given for the literal `let`s, the runtime
layer, the decrement steps and the decrement header certificate (`decrements`) for the `dec`s, and
the constructor layer, the setter header certificate and room for increments by `headroom` of a
new object's count `1` (`constructors`) for the constructors. -/
theorem checkCoveredContract_sound
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat}
    {P : List (Decl .impure)} {functions : Name → Option Clight.Function}
    {contract : LetDecl .impure → Code .impure → Bool}
    {covered : List FVarId → Code .impure → Bool}
    {ghost : MpzGhost} {entry : BlockAllocation} {headroom : Nat}
    (coveredSound : ∀ owned code, ReturnTypeReadiness.CodeReady directContext returnType code →
      covered owned code = true →
      CoveredRunReady certified program runtime projectionIds primitives directContext returnType
        caller signatures frame finalHeadroom headroom owned code)
    (calls : ∀ owned, CallsRefineAt (WithCounts headroom fun allocation state memory =>
        CoveredFact frame owned state ∧ MpzTied ghost entry allocation state memory)
      program runtime projectionIds P functions primitives.call)
    (contractLet : ∀ declaration next, contract declaration next = true →
      Nonempty (ContractLet program directContext caller functions P primitives declaration next))
    (literals :
      (∃ functionDeclaration : Decl .impure, directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params }) ∧
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64 ∧
        Nonempty
          (Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (decrements :
      RefCountRuntimeLayer.Includes runtime ∧
        CertiLean.Runtime.DecrementRefinement primitives ∧
        Nonempty
          (OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
            runtimeHeader))
    (constructors :
      ConstructorRuntimeLayer.Includes runtime program projectionIds ∧
        Nonempty
          (Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader) ∧
        1 + headroom < 2 ^ 31) :
    ∀ {fuel : Nat} {owned : List FVarId} {code : Code .impure},
      ReturnTypeReadiness.CodeReady directContext returnType code →
      checkCoveredContract directContext contract covered fuel owned code = true →
        CoveredContractReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom P functions (MpzTied ghost entry)
          headroom owned code
  | 0, owned, code, ready, checked => by
      exact .covered (coveredSound _ _ ready (by simpa [checkCoveredContract] using checked))
  | fuel + 1, owned, code, ready, checked => by
      cases code with
      | «let» declaration next =>
          simp only [checkCoveredContract, Bool.or_eq_true, Bool.and_eq_true] at checked
          rcases checked with (⟨⟨accepted | natural, fresh⟩, nextChecked⟩ | constructed) | tail
          · obtain ⟨call⟩ := contractLet declaration next accepted
            exact .contractLet (calls owned) call
              (fun other member => by
                have differs := List.all_eq_true.mp fresh other member
                simpa using differs)
              (checkCoveredContract_sound coveredSound calls contractLet literals decrements
                constructors ready.letDecl_next nextChecked)
          · obtain ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, ⟨literalHeader⟩⟩ :=
              literals
            obtain ⟨_, valueShape, range, objectType⟩ := JoinBodyReady.naturalValue_sound natural
            exact .natural directContext_eq literalHeader literalRefinement valueShape range
              objectType
              (fun other member => by
                have differs := List.all_eq_true.mp fresh other member
                simpa using differs)
              (checkCoveredContract_sound coveredSound calls contractLet
                ⟨⟨functionDeclaration, directContext_eq⟩, literalRefinement, ⟨literalHeader⟩⟩
                decrements constructors ready.letDecl_next nextChecked)
          · obtain ⟨⟨functionDeclaration, directContext_eq⟩, _, _⟩ := id literals
            obtain ⟨includes, ⟨setterHeader⟩, room⟩ := id constructors
            cases valueShape : declaration.value with
            | ctor info arguments =>
                simp only [valueShape, Bool.and_eq_true] at constructed
                obtain ⟨reference, rest⟩ := constructed
                cases idsFound : OwnedLocals.ofArguments arguments.toList with
                | none => simp [idsFound] at rest
                | some ids =>
                    simp only [idsFound, Bool.and_eq_true] at rest
                    obtain ⟨objectChecked, rest⟩ := rest
                    cases keptFound : CertiLean.Runtime.consumeOwned ids owned with
                    | none => simp [keptFound] at rest
                    | some kept =>
                        simp only [keptFound, Bool.and_eq_true] at rest
                        obtain ⟨fresh, nextChecked⟩ := rest
                        exact .constructor includes directContext_eq setterHeader valueShape
                          (fun allScalar => by
                            rw [allScalar] at reference
                            exact absurd reference (by decide))
                          (OwnedLocals.eq_of_ofArguments idsFound)
                          (fun id member => by
                            have accepted := List.all_eq_true.mp objectChecked id member
                            cases lookup : directContext.localType id with
                            | none => simp [lookup] at accepted
                            | some type =>
                                simp only [lookup] at accepted
                                exact ⟨type, rfl, accepted⟩)
                          (CertiLean.Runtime.consumeOwned_perm keptFound) room
                          (fun other member => by
                            have differs := List.all_eq_true.mp fresh other member
                            simpa using differs)
                          (checkCoveredContract_sound coveredSound calls contractLet literals
                            decrements constructors ready.letDecl_next nextChecked)
            | _ => simp [valueShape] at constructed
          · exact .covered (coveredSound _ _ ready tail)
      | dec objectId count check persistent objects next =>
          cases persistent with
          | true =>
              simp only [checkCoveredContract, Bool.not_true, Bool.false_and,
                Bool.false_or] at checked
              exact .covered (coveredSound _ _ ready checked)
          | false =>
              simp only [checkCoveredContract, Bool.not_false, Bool.true_and, Bool.or_eq_true,
                Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
              rcases checked with ⟨⟨one, none_eq⟩, rest⟩ | tail
              · subst one
                subst none_eq
                split at rest
                · rename_i kept found
                  obtain ⟨includes, decrementRefinement, ⟨header⟩⟩ := decrements
                  cases ready with
                  | decrement nextReady =>
                    exact .decCall includes decrementRefinement header
                      (CertiLean.Runtime.consumeOwned_perm found)
                      (checkCoveredContract_sound coveredSound calls contractLet literals
                        ⟨includes, decrementRefinement, ⟨header⟩⟩ constructors nextReady rest)
                · cases rest
              · exact .covered (coveredSound _ _ ready tail)
      | cases cases =>
          obtain ⟨typeName, resultType, discriminant, ⟨alternatives⟩⟩ := cases
          simp only [checkCoveredContract, Bool.or_eq_true, Bool.and_eq_true,
            List.all_eq_true] at checked
          rcases checked with ⟨discriminantChecked, armsChecked⟩ | tail
          · have armsReady : ∀ alternative ∈ alternatives,
                CoveredContractReady certified program runtime projectionIds primitives
                  directContext returnType caller signatures frame finalHeadroom P functions
                  (MpzTied ghost entry) headroom owned alternative.getCode := by
              intro alternative member
              cases ready with
              | cases alternativesReady =>
                have codeReady :
                    ReturnTypeReadiness.CodeReady directContext returnType
                      alternative.getCode := by
                  cases alternativesReady alternative member with
                  | constructor hcode => exact hcode
                  | default hcode => exact hcode
                exact checkCoveredContract_sound coveredSound calls contractLet literals
                  decrements constructors codeReady (armsChecked alternative member).2
            have joinPoints : ∀ alternative ∈ alternatives,
                Direct.emitJoinPoints directContext alternative.getCode = .ok [] := by
              intro alternative member
              have empty := (armsChecked alternative member).1
              split at empty
              · assumption
              · cases empty
            split at discriminantChecked
            · rename_i type lookup
              split at discriminantChecked
              · rename_i route
                split at discriminantChecked
                · rename_i uint8
                  exact .scalarSwitch route lookup uint8 joinPoints armsReady
                · cases discriminantChecked
              · rename_i route
                have uint8 := eq_of_isConstType discriminantChecked
                subst uint8
                exact .scalarIf lookup route joinPoints armsReady
            · cases discriminantChecked
          · exact .covered (coveredSound _ _ ready tail)
      | _ => exact .covered (coveredSound _ _ ready checked)

/-- The comparison primitives and the narrow `toNat` conversions of the source model are pure,
for the `contractLet` premise of `checkCoveredContract_sound`. -/
theorem comparisonCall_pure {primitives : Runtime.Primitives}
    (model : primitives.call = Source.Model.prims.call) {name : Name}
    (comparison : name ∈ CallResultType.contractNames ++ Source.Model.narrowToNatNames) :
    ∀ arguments state finalState result, primitives.call name arguments state finalState result →
      finalState = state ∧ ∀ address, result ≠ .heap address := by
  intro arguments state finalState result call
  rw [model] at call
  exact Source.Model.Prim.comparison_keeps comparison call

end CertiLean.CompCert.V318.Concrete.Runtime
