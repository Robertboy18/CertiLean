/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.ScalarProjLet

/-!
# The counted scalar projection step

A `let y := sproj[n, k] x` reads a scalar field of the constructor object of `x` with the getter
`lean_ctor_get_<T>`. Its simulation (`LocatedEntryRelation.scalarProjectionLetSimulation`) needs
the scalar areas of the constructor objects of the source heap related to the target memory
(`ScalarHeapReady`). The counted simulations (`CountedLocatedRecursiveWith`, `Heap/Counted.lean`)
carry the entry premises `CountsReady headroom` and a fact of the source state; the counted steps
with one further entry premise `extra` (`ScalarSetters.countedScalarSetRecursiveWith`,
`Heap/Counted/LetSteps.lean`) carry a third one. This module gives the `sproj` step in that form, at
every `extra` that gives `ScalarHeapReady`.

* `LocatedEntryRelation.countedScalarProjectionLetRecursiveWith`: the `sproj` step at the entry
  premises `CountsReady headroom`, a fact of the source state and `extra`, at every result
  relation, Clight tail and lexical root. The getter call keeps every existing block and the
  assignment writes the destination local, so the counts carry over
  (`LetCallOutcome.countsReady`), `extra` carries over by its `KeepsLetAssign` (for
  `ScalarHeapReady`, `ScalarHeapReady.keepsLetAssign`), and the fact after the step is the
  transport of the fact before it.

It holds for every program, function, `sproj` let, continuation, fact and `extra`.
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
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

namespace LocatedEntryRelation

/--
The counted `sproj` step with one further entry premise `extra`, at every result relation
`resultRelation`, Clight tail `clightTail` and lexical root `root`: a `let y := sproj[n, k] x`
whose result type is the expression of the scalar field type `fieldType` (`typed`), with `k` a
multiple of the field's width (`aligned`) and `8 * n + k < 2 ^ 32` (`fit`), at little-endian
primitives (`littleEndian`) and the projection identifiers of the generated-main inline header,
extends a simulation of its continuation `next` under the entry premises `CountsReady headroom`,
`nextFact` and `extra` to one of the `let` under `CountsReady headroom`, `fact` and `extra`, when
`extra` gives `ScalarHeapReady` (`scalarReady`) and survives the step (`keeps`), and every
evaluation of the `let` from a state with `fact`, followed by the write of `y`, reaches a state with
`nextFact` (`transport`). `certificate`, `composites_eq`, `getters`, `functionNames` and
`compatibility` are the premises of `scalarProjectionLetSimulation`; at `extra := ScalarHeapReady`,
`scalarReady` is the identity and `keeps` is `ScalarHeapReady.keepsLetAssign`.
-/
theorem countedScalarProjectionLetRecursiveWith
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
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    (certificate :
      GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {declaration : LetDecl .impure}
    {next : Code .impure}
    {root : Option LexicalRoot}
    {clightTail : List Clight.Statement}
    {wordIndex offset : Nat}
    {objectId : FVarId}
    {fieldType : ScalarFieldType}
    (valueShape : declaration.value = .sproj wordIndex offset objectId)
    (typed : fieldType.supported.expr = declaration.type)
    (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
    (fit : 8 * wordIndex + offset < UInt32.size)
    (littleEndian : primitives.byteOrder = .little)
    {headroom : Nat}
    {fact nextFact : Runtime.State → Prop}
    {extra : BlockAllocation → Runtime.State → Memory.State → Prop}
    (scalarReady :
      ∀ {allocation : BlockAllocation} {state : Runtime.State} {memory : Memory.State},
        extra allocation state memory → ScalarHeapReady allocation state memory)
    (keeps : KeepsLetAssign extra)
    (transport :
      ∀ {source : Runtime.State} {value : Runtime.Value},
        fact source →
          EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              value →
            nextFact (source.write declaration.fvarId value))
    (nextRecursive :
      LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
        primitives Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
        sourceResult resultRelation next clightTail root
        (entryPremises :=
          [CountsReady headroom, fun _ sourceState _ => nextFact sourceState, extra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      Program.GeneratedMainInlineHeader.identifiers.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.let declaration next) clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, extra]) := by
  intro reservedValid rootAvoids rootBelow localsUnreserved loweringState targetTemps allocation
    targetMemory sourceState located counts holds extraHeld sourceTyped rootExtension rootFrame
    sourceExecution
  exact scalarProjectionLetSimulation certificate composites_eq getters functionNames
    compatibility valueShape typed aligned fit littleEndian located (scalarReady extraHeld)
    sourceTyped
    sourceExecution
    fun outcome valueStep preservation childLocated childTyped nextExecution =>
      nextRecursive reservedValid rootAvoids rootBelow localsUnreserved childLocated
        (outcome.countsReady preservation counts rfl) (transport holds valueStep)
        (keeps outcome.initialRelation.runtime outcome.finalRelation.runtime rfl
          outcome.allocationExtension preservation outcome.destinationLookup outcome.assignment
          extraHeld)
        childTyped (rootExtension.trans outcome.allocationExtension)
        ((rootFrame.trans
            (preservation.preservesReservedBlocks fun block member =>
              rootFrame.validBlock (reservedValid block member))).assignLocation
          (assignedMemory := outcome.finalMemory)
          (localsUnreserved outcome.destinationLookup) outcome.assignment)
        nextExecution

end LocatedEntryRelation

end CertiLean.CompCert.V318.Concrete.Runtime
