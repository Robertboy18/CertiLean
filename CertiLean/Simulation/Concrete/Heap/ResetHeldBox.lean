/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.CountedSet
import CertiLean.Simulation.Concrete.Heap.CoveredResetCalls

/-!
# Tagged boxes before the reuse switch of a reset block

In the body `let x := 1; let y := box x; jp reusejp z := body; cases f ...` of a `resetjp` join
point, a box of a scalar of a type whose boxes are tagged words (`taggedBoxType?`: `UInt8`,
`UInt16`, `UInt32`) runs between the entry of the reset block and its reuse switch. It keeps the
heap and binds a tagged value, so the fact at the reuse switch holds with `y` owned.

* `TaggedBoxFacts`: the facts of the runtime, its header and the primitives that the box needs.
* `TaggedBoxFacts.nonempty_of_build`: they hold at the specialized-boxing extension of every
  runtime, at every built runtime header and at the concrete boxes of every primitives.
* `LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursive`: such a box extends a counted
  simulation of the code after it at `ResetReuseEntryHeldCells` of `y :: held` and a fact that
  local writes keep to one of the `let` at `ResetReuseEntryHeldCells` of `held` and that fact.

It holds for every program, runtime, context, frame, list of locals, list of indices, size, token,
flag, cell list and state.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

/--
The facts that a tagged box step needs, as one premise: `runtime` includes the specialized-boxing
layer (`includes`), the runtime header has the box header of every specialized boxing type
(`header`), and the boxes of `primitives` refine `BoxEvaluation` (`boxing`).
-/
structure TaggedBoxFacts (runtime : Runtime.Interface) (runtimeHeader : Program.HeaderBoundary)
    (primitives : Runtime.Primitives) where
  /-- The specialized-boxing layer of the runtime. -/
  includes : ScalarBoxingRuntimeLayer.Includes runtime
  /-- The box header of every specialized boxing type. -/
  header :
    ∀ type : Correspondence.ScalarBoxingType,
      Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader type
  /-- The boxing refinement of the primitives. -/
  boxing : Runtime.BoxingRefinement primitives

/-- The facts that a tagged box needs hold at the specialized-boxing extension of every runtime
`base`, at every runtime header that `Clight1.RuntimeHeader.build` returns in the LP64 context,
and at the concrete boxes of every `primitives`. -/
theorem TaggedBoxFacts.nonempty_of_build (base : Runtime.Interface)
    (primitives : CertiLean.Runtime.Primitives) {importedInitializationFunctions : List String}
    {runtimeHeader : Program.HeaderBoundary}
    (built :
      Clight1.RuntimeHeader.build LP64ClightContext.context importedInitializationFunctions =
        .ok runtimeHeader) :
    Nonempty
      (TaggedBoxFacts (ScalarBoxingRuntimeLayer.extend base) runtimeHeader
        primitives.withConcreteBoxing) :=
  ⟨{ includes := ScalarBoxingRuntimeLayer.includes_extend base
     header := fun type =>
       Classical.choice (Clight1.ScalarBoxingHeader.boxCertificate_of_build _ _ _ type built)
     boxing := CertiLean.Runtime.withConcreteBoxing_refines primitives }⟩

/--
**A tagged box before the reuse switch of a reset block, keeping a fact and an entry
premise.** A `let y := box x` at a type of `taggedBoxType?` (`UInt8`, `UInt16`, `UInt32`)
extends a counted simulation of its continuation `next` from `headroom` at
`ResetReuseEntryHeldCells` of the owned locals `y :: held` and a fact `keep` to one of the `let`
from `headroom` at `ResetReuseEntryHeldCells` of `held` and
`keep`, with the same frame, masked locals, indices, size, token, flag and open cells `cells`, at
the same result relation, execution continuation, lexical root `root` and Clight tail `clightTail`,
for every program, runtime that includes the specialized-boxing layer, primitives whose boxes refine
`BoxEvaluation`, context, frame, list of locals, list of indices, list of cells and headroom, when
`1 + headroom < 2 ^ 31`, `y` has a name that none of `held`, `masked`, `token`, `flag` and the
locals `guarded` has and a write of a local whose name no local of `guarded` has keeps `keep`
(`keepWrite`), and for every entry premise `extra` that the target step of every box execution
`ScalarBoxingExecution` from a located entry of the `let` keeps, given that the box keeps the
source state (`extraTransport`). It is
`countedBoxLetRecursiveWith`: the box keeps the state and binds a tagged word (the
cases of `BoxingRefinement.box` at `taggedBoxType?`), which is no heap reference and no unboxed
scalar (`ResetReuseEntryHeldCells.writeOwned`).
-/
theorem LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursiveWith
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure} {next : Code .impure}
    {sourceType : Expr} {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (tagged : taggedBoxType? sourceType = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ declaration.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31)
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraTransport :
      ∀ {type : Correspondence.ScalarBoxingType} {loweringState : ToClight.State}
        {entryContinuation continuation :
          ClightSemantics.Continuation
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {locals :
          ClightSemantics.LocalEnvironment
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {targetTemps :
          ClightSemantics.TempEnvironment
            (clightModel program (ScalarBoxingRuntimeLayer.extend runtime))}
        {allocation : BlockAllocation} {targetMemory : Memory.State}
        {sourceState evaluatedState : CertiLean.Runtime.State}
        {destination : LetLocal directContext LP64ClightContext.context loweringState declaration}
        {fresh :
          ToClight.FreshTemporaryCertificate LP64ClightContext.context loweringState
            (ScalarBoxing.boxClightResult LP64ClightContext.context type)}
        {sourceInput value : CertiLean.Runtime.Value}
        {read :
          AllocationCapturedLocalRead program (ScalarBoxingRuntimeLayer.extend runtime)
            directContext loweringState locals targetTemps allocation targetMemory valueId
            sourceInput},
        LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend runtime) projectionIds
            directContext lowered.function lowered.stringTable entryContinuation loweringState
            locals targetTemps allocation targetMemory sourceJoins sourceState
            (.let declaration next) clightTail root →
          ∀ execution :
            ScalarBoxingExecution runtime program primitives type (scalarBoxHeader type)
              projectionIds lowered.function continuation locals targetTemps allocation sourceState
              evaluatedState targetMemory destination fresh valueId sourceInput value read,
            evaluatedState = sourceState →
            extra allocation sourceState targetMemory →
              extra execution.targetExecution.runtimeOutcome.laterAllocation
                (evaluatedState.write declaration.fvarId value)
                execution.targetExecution.finalMemory)
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives projectionIds directContext lowered functionContinuation
        executionContinuation targetLocals rootAllocation sourceJoins sourceResult resultRelation
        next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame
            (declaration.fvarId :: held) masked indices size token flag cells state ∧ keep state,
            extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation (.let declaration next) clightTail
      root
      (entryPremises :=
        [CountsReady headroom, fun _ state _ => ResetReuseEntryHeldCells directContext frame held
          masked indices size token flag cells state ∧ keep state, extra]) :=
  LocatedEntryRelation.countedBoxLetRecursiveWith (certified := certified) includes
    scalarBoxHeader checkedProgramInput functionNames boxingRefinement littleEndian valueShape room
    (fun holds evaluation => by
      obtain ⟨_, _, boxed⟩ := (EvalLet.box_iff _ _ _ _ _ _ _).mp (valueShape ▸ evaluation)
      cases boxingRefinement.box _ _ _ _ _ boxed <;>
        first
        | exact absurd tagged (by decide)
        | exact ⟨holds.1.writeOwned fresh maskedFresh tokenFresh flagFresh (by nofun)
            (fun same _ => by cases same), keepWrite holds.2 guardedFresh⟩)
    (fun located execution =>
      extraTransport located execution <| by
        obtain ⟨_, _, boxed⟩ :=
          (EvalLet.box_iff _ _ _ _ _ _ _).mp (valueShape ▸ execution.sourceEvaluation)
        cases boxingRefinement.box _ _ _ _ _ boxed <;>
          first
          | exact absurd tagged (by decide)
          | rfl)
    nextRecursive

/--
**A tagged box before the reuse switch of a reset block, keeping a fact.** A `let y := box x` at a
type of `taggedBoxType?` (`UInt8`, `UInt16`, `UInt32`) extends a counted simulation of its
continuation `next` from `headroom` at `ResetReuseEntryHeldCells` of the owned locals `y :: held`
and a fact `keep` to one of the `let` from `headroom` at `ResetReuseEntryHeldCells` of `held` and
`keep`, under the premises of `LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursiveWith`
other than those on `extra`. It is that theorem at the premise `True`.
-/
theorem LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursive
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
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    (includes : ScalarBoxingRuntimeLayer.Includes runtime)
    (scalarBoxHeader :
      ∀ type : Correspondence.ScalarBoxingType,
        Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
          LP64ClightContext.context runtimeHeader type)
    (checkedProgramInput : program.input = certified.program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (boxingRefinement : Runtime.BoxingRefinement primitives)
    (littleEndian : primitives.byteOrder = .little)
    {declaration : LetDecl .impure} {next : Code .impure}
    {sourceType : Expr} {valueId : FVarId}
    (valueShape : declaration.value = .box sourceType valueId)
    (tagged : taggedBoxType? sourceType = true)
    {frame : List CertiLean.Runtime.Value} {held masked : List FVarId} {indices : List Nat}
    {size : Nat} {token flag : FVarId} {cells : List CertiLean.Runtime.Address}
    (fresh : ∀ other ∈ held, other.name ≠ declaration.fvarId.name)
    (maskedFresh : ∀ other ∈ masked, other.name ≠ declaration.fvarId.name)
    (tokenFresh : token.name ≠ declaration.fvarId.name)
    (flagFresh : flag.name ≠ declaration.fvarId.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ declaration.fvarId.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    {headroom : Nat}
    (room : 1 + headroom < 2 ^ 31)
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => ResetReuseEntryHeldCells directContext frame (declaration.fvarId :: held)
          masked indices size token flag cells state ∧ keep state) next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun state => ResetReuseEntryHeldCells directContext frame held masked indices size token
        flag cells state ∧ keep state)
      (.let declaration next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (LocatedEntryRelation.countedHeldTaggedBoxCellsKeptRecursiveWith (certified := certified)
      includes scalarBoxHeader checkedProgramInput functionNames boxingRefinement littleEndian
      valueShape tagged fresh maskedFresh tokenFresh flagFresh guardedFresh keepWrite room
      (extra := fun _ _ _ => True) (fun _ _ _ _ => trivial)
      (LocatedRecursiveWith.withTrue_iff.mpr nextRecursive))

end CertiLean.CompCert.V318.Concrete.Runtime
