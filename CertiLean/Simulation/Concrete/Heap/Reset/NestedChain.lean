/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Reset.HolderHeldJoin

/-!
# Reset blocks nested at every depth

Lean's expansion of an update `{ a with b := { a.b with c := { a.b.c with n := m } } }` nests
reset blocks: the body of the reset join point of `a` reads the fields of `a.b` and resets it, the
body of that block reads the fields of `a.b.c` and resets it, and so on. The reuse body of each
inner block is the reuse switch of the block around it, so the reuse switches run from the
innermost block outwards.

* `NestedResetSimulation`: the simulation that a reset block in the body of an enclosing reset
  block has at the entry fact of that body and a kept fact, given one of the code that it runs at
  its end (its reuse body) at the entry fact of the enclosing body at its owned locals.
* `NestedResetSimulation.held`: the innermost block, whose body runs held steps before its reuse
  switch (`JumpStructuralEnvironment.countedCoveredResetNestedHeldReuseKeptRecursive`).
* `NestedResetSimulation.holder`: a block whose body reads the fields of a holder and runs the
  reset block of that holder, whose reuse body is the reuse switch of the block. From
  `NestedResetSimulation` of the inner block at the facts of each arm of the block, the block has
  `NestedResetSimulation` itself, with the fact `pre` that the field reads start from.

* `NestedResetSimulationSplit`, `NestedResetSimulationWith`, `NestedResetSimulationWith.held`,
  `NestedResetSimulationSplit.holder`: the same under one further entry premise `extra` of the
  block and one further entry premise `bodyExtra` of its reuse body on the entry allocation, source
  state and target memory (`NestedResetSimulationWith` is the case `bodyExtra := extra`). The field
  reads of a holder run before its steps, so `extra` needs to be kept by the reads and the entry
  steps of the block only, and `bodyExtra` by the steps of the reuse bodies. At `extra := True`
  they are the three above (`NestedResetSimulationWith.true_iff`).

So `held` and then `holder` once per enclosing level give every nesting depth by one proof. They
hold for every program, runtime, context, frame, list of locals, list of indices and state.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
`NestedResetSimulation … sourceJoins root headroom frame held outerMasked outerIndices outerSize
outerToken outerFlag cells blockFacts keep block clightTail bodyJoins bodyHeadroom bodyHeld body`:
when the code `body`, which the reset block `block` runs at its end, has a simulation from
`bodyHeadroom` under the join environment `bodyJoins` at the entry fact `ResetReuseEntryHeldCells
directContext frame bodyHeld outerMasked outerIndices outerSize outerToken outerFlag cells` of the
body of an enclosing reset block and `keep`, for every continuation with the call continuation of
`executionContinuation` and every emitted lowering of `body`, then `block` has a counted simulation
from `headroom` under `sourceJoins` at that entry fact at the owned locals `held`, the facts
`blockFacts` and `keep`, under lexical entries anchored at `root` and before the Clight tail
`clightTail`. The entry fact names the field locals `outerMasked` at `outerIndices` of an object of
`outerSize` fields, the token `outerToken` and flag `outerFlag` of the enclosing block, and the open
reuse cells `cells` of the blocks around it.
-/
def NestedResetSimulation (program : CheckedProgram) (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives) (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context) (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
    (sourceJoins : JoinEnv) (sourceResult : ExecResult (Runtime.model primitives))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (root : Option LexicalRoot) (headroom : Nat) (frame : List CertiLean.Runtime.Value)
    (held outerMasked : List FVarId) (outerIndices : List Nat) (outerSize : Nat)
    (outerToken outerFlag : FVarId) (cells : List CertiLean.Runtime.Address)
    (blockFacts keep : CertiLean.Runtime.State → Prop) (block : Code .impure)
    (clightTail : List Clight.Statement) (bodyJoins : JoinEnv) (bodyHeadroom : Nat)
    (bodyHeld : List FVarId) (body : Code .impure) : Prop :=
  (∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
    bodyContinuation.callContinuation = executionContinuation.callContinuation →
      ∀ {surfaceBody : Surface.Statement} {bodyInitialState bodyFinalState : ToClight.State}
        {clightBodies : List Clight.Statement}
        (bodyLowering :
          SingletonEmittedCodeLowering directContext LP64ClightContext.context body surfaceBody
            bodyInitialState bodyFinalState clightBodies),
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation bodyContinuation
          targetLocals rootAllocation bodyJoins sourceResult resultRelation body
          bodyLowering.lowering.clightJoins root
          (entryPremises :=
            [CountsReady bodyHeadroom,
              fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame bodyHeld
                outerMasked outerIndices outerSize outerToken outerFlag cells sourceState ∧
                  keep sourceState])) →
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun source => (ResetReuseEntryHeldCells directContext frame held outerMasked outerIndices
          outerSize outerToken outerFlag cells source ∧ blockFacts source) ∧ keep source)
      block root clightTail

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
`NestedResetSimulationSplit … body extra bodyExtra` is `NestedResetSimulation … body` under one
further entry premise `extra` of the block and one further entry premise `bodyExtra` of its reuse
body: when the code `body`, which the reset block `block` runs at its end, has a simulation from
`bodyHeadroom` under `bodyJoins` at the entry fact `ResetReuseEntryHeldCells directContext frame
bodyHeld outerMasked outerIndices outerSize outerToken outerFlag cells`, `keep` and `bodyExtra`,
for every continuation with the call continuation of `executionContinuation` and every emitted
lowering of `body`, then `block` has a simulation from `headroom` under `sourceJoins` at that entry
fact at the owned locals `held`, the facts `blockFacts`, `keep` and `extra`, under lexical entries
anchored at `root` and before the Clight tail `clightTail`. The field reads of a chain come before
its steps, so `extra` may be a premise that the reads keep and the steps do not.
-/
def NestedResetSimulationSplit (program : CheckedProgram) (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives) (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context) (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
    (sourceJoins : JoinEnv) (sourceResult : ExecResult (Runtime.model primitives))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (root : Option LexicalRoot) (headroom : Nat) (frame : List CertiLean.Runtime.Value)
    (held outerMasked : List FVarId) (outerIndices : List Nat) (outerSize : Nat)
    (outerToken outerFlag : FVarId) (cells : List CertiLean.Runtime.Address)
    (blockFacts keep : CertiLean.Runtime.State → Prop) (block : Code .impure)
    (clightTail : List Clight.Statement) (bodyJoins : JoinEnv) (bodyHeadroom : Nat)
    (bodyHeld : List FVarId) (body : Code .impure)
    (extra bodyExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  (∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)},
    bodyContinuation.callContinuation = executionContinuation.callContinuation →
      ∀ {surfaceBody : Surface.Statement} {bodyInitialState bodyFinalState : ToClight.State}
        {clightBodies : List Clight.Statement}
        (bodyLowering :
          SingletonEmittedCodeLowering directContext LP64ClightContext.context body surfaceBody
            bodyInitialState bodyFinalState clightBodies),
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
          primitives projectionIds directContext lowered functionContinuation bodyContinuation
          targetLocals rootAllocation bodyJoins sourceResult resultRelation body
          bodyLowering.lowering.clightJoins root
          (entryPremises :=
            [CountsReady bodyHeadroom,
              fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame bodyHeld
                outerMasked outerIndices outerSize outerToken outerFlag cells sourceState ∧
                  keep sourceState,
              bodyExtra])) →
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      projectionIds directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation sourceJoins sourceResult resultRelation block clightTail root
      (entryPremises :=
        [CountsReady headroom,
          fun _ source _ => (ResetReuseEntryHeldCells directContext frame held outerMasked
            outerIndices outerSize outerToken outerFlag cells source ∧ blockFacts source) ∧
              keep source,
          extra])

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
`NestedResetSimulationWith … body extra` is `NestedResetSimulation … body` under one further entry
premise `extra` on the entry allocation, source state and target memory: when the code `body`, which
the reset block `block` runs at its end, has a simulation from `bodyHeadroom` under `bodyJoins` at
the entry fact `ResetReuseEntryHeldCells directContext frame bodyHeld outerMasked outerIndices
outerSize outerToken outerFlag cells`, `keep` and `extra`, for every continuation with the call
continuation of `executionContinuation` and every emitted lowering of `body`, then `block` has a
simulation from `headroom` under `sourceJoins` at that entry fact at the owned locals `held`, the
facts `blockFacts`, `keep` and `extra`, under lexical entries anchored at `root` and before the
Clight tail `clightTail`. At `extra := True` it is `NestedResetSimulation`
(`NestedResetSimulationWith.true_iff`).
It is `NestedResetSimulationSplit` at `extra` for both the block and its reuse body.
-/
abbrev NestedResetSimulationWith (program : CheckedProgram) (runtime : Runtime.Interface)
    (primitives : Runtime.Primitives) (projectionIds : ProjectionHeaderClight.Identifiers)
    (directContext : Direct.Context) (lowered : ToClight.LoweredFunction)
    (functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime))
    (targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime))
    (rootAllocation : BlockAllocation) (reserved : Block → Prop) (rootMemory : Memory.State)
    (sourceJoins : JoinEnv) (sourceResult : ExecResult (Runtime.model primitives))
    (resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop)
    (root : Option LexicalRoot) (headroom : Nat) (frame : List CertiLean.Runtime.Value)
    (held outerMasked : List FVarId) (outerIndices : List Nat) (outerSize : Nat)
    (outerToken outerFlag : FVarId) (cells : List CertiLean.Runtime.Address)
    (blockFacts keep : CertiLean.Runtime.State → Prop) (block : Code .impure)
    (clightTail : List Clight.Statement) (bodyJoins : JoinEnv) (bodyHeadroom : Nat)
    (bodyHeld : List FVarId) (body : Code .impure)
    (extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop) : Prop :=
  NestedResetSimulationSplit program runtime primitives projectionIds directContext lowered
    functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
    sourceJoins sourceResult resultRelation root headroom frame held outerMasked outerIndices
    outerSize outerToken outerFlag cells blockFacts keep block clightTail bodyJoins bodyHeadroom
    bodyHeld body extra extra

/-- `NestedResetSimulationWith` at the trivial premise `True` is `NestedResetSimulation`, for every
program, runtime, context, frame, list of locals, list of indices and fact: both entry premise lists
differ by the trivial premise only (`LocatedRecursiveWith.withTrue_iff`). -/
theorem NestedResetSimulationWith.true_iff
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context} {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot} {headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {held outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId} {cells : List CertiLean.Runtime.Address}
    {blockFacts keep : CertiLean.Runtime.State → Prop} {block : Code .impure}
    {clightTail : List Clight.Statement} {bodyJoins : JoinEnv} {bodyHeadroom : Nat}
    {bodyHeld : List FVarId} {body : Code .impure} :
    NestedResetSimulationWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation root headroom frame held outerMasked outerIndices
        outerSize outerToken outerFlag cells blockFacts keep block clightTail bodyJoins bodyHeadroom
        bodyHeld body (fun _ _ _ => True) ↔
      NestedResetSimulation program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation root headroom frame held outerMasked outerIndices
        outerSize outerToken outerFlag cells blockFacts keep block clightTail bodyJoins bodyHeadroom
        bodyHeld body :=
  ⟨fun simulation reuseBodyRecursive => LocatedRecursiveWith.withTrue_iff.mp
      (simulation fun {_} same {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mpr (reuseBodyRecursive same bodyLowering)),
    fun simulation reuseBodyRecursive => LocatedRecursiveWith.withTrue_iff.mpr
      (simulation fun {_} same {_ _ _ _} bodyLowering =>
        LocatedRecursiveWith.withTrue_iff.mp (reuseBodyRecursive same bodyLowering))⟩

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The innermost nested reset block, under a further entry premise.** The reset block of
`JumpStructuralEnvironment.countedCoveredResetNestedHeldReuseKeptExtra` has
`NestedResetSimulationWith` at its entry facts `ResetPositions` and `ObjectLocalsBoxed`, any
further fact `pre`, `keep` and the premise `extra`, with its reuse body `reuseJoin.value` under the
join environment that adds `decl` and `reuseJoin`, from `headroom`, at the owned locals
`z :: restOwned`, under the premises of that theorem, for every frame, list of owned locals, list
of open cells, fact `keep` and `pre`, list of guarded locals, steps and premise `extra` that the
held steps and the reuse switch keep: that theorem, whose entry fact is weaker.
-/
theorem NestedResetSimulationWith.held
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
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {extra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {held : List FVarId} {cost : Nat}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function
        (fun _ => none) token.fvarId flag.fvarId
        (sw.masked ++ ((guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned))
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        [] (sw.masked ++ owned) decl.value held cost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31) (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (guardedReuseFresh : ∀ other ∈ guarded,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (extraStore : KeepsScalarStoreExtend extra)
    (extraConstructor :
      ∀ {info : CtorInfo} {localId : FVarId} {allocation laterAllocation : BlockAllocation}
        {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value},
        sourceState.allocateConstructor info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation ids.release.projection reserved allocation
            sourceState targetMemory) →
          (info.usize = 0 → info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState localId value).heap
                laterMemory) →
          extra allocation sourceState targetMemory →
            extra laterAllocation
              ((Runtime.model primitives).write evaluatedState localId value) laterMemory)
    (extraBox :
      ∀ {joins : JoinEnv} {tail : List Clight.Statement}
        {scalarBoxHeader :
          ∀ type : Correspondence.ScalarBoxingType,
            Clight1.ScalarBoxingHeader.BoxHeaderBoundaryCertificate
              LP64ClightContext.context runtimeHeader type}
        {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
        {type : Correspondence.ScalarBoxingType} {loweringState : ToClight.State}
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
        LocatedEntryRelation program (ScalarBoxingRuntimeLayer.extend runtime)
            ids.release.projection directContext lowered.function lowered.stringTable
            entryContinuation loweringState locals targetTemps allocation targetMemory joins
            sourceState (.let declaration next) tail root →
          ∀ execution :
            ScalarBoxingExecution runtime program primitives type (scalarBoxHeader type)
              ids.release.projection lowered.function continuation locals targetTemps allocation
              sourceState evaluatedState targetMemory destination fresh valueId sourceInput value
              read,
            evaluatedState = sourceState →
            extra allocation sourceState targetMemory →
              extra execution.targetExecution.runtimeOutcome.laterAllocation
                (evaluatedState.write declaration.fvarId value)
                execution.targetExecution.finalMemory)
    (extraSetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation ids.release.projection program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          extra allocation later laterMemory)
    (extraObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        extra allocation source memory →
          GeneratedFunctionStateRelation ids.release.projection program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ids.release.projection.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          extra allocation later laterMemory)
    {pre : CertiLean.Runtime.State → Prop} :
    NestedResetSimulationWith program runtime primitives ids.release.projection directContext
      lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation root (headroom + cost + sw.masked.length) frame
        (sw.origin :: owned)
      outerMasked outerIndices outerSize outerToken outerFlag cells
      (fun source => (ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ pre source)
      keep (.jp decl next) clightTail ((sourceJoins.insert decl).insert reuseJoin) headroom
        (z.fvarId :: restOwned) reuseJoin.value extra :=
  fun reuseBodyRecursive => by
    intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
    exact JumpStructuralEnvironment.countedCoveredResetNestedHeldReuseKeptExtra
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
      compatibility argumentsEnvironment header structural switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named
      outerFresh guardedFresh keepWrite keepHeap keepScalar keepUSize constructorIncludes
      setterIncludes objectSetHeader tagHeader setters littleEndian steps literalRefinement
      reuseSwitch reuseTarget reuseParams flagType reference room bounded fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh
      guardedReuseFresh ownedAllocFresh restKept extraLetAssign extraJump extraIncrement
      extraDecrement extraRelease extraPreserve extraStore extraConstructor extraBox @extraSetTag
      @extraObjectSet reuseBodyRecursive
      valid avoids below unreserved located counts
      ⟨⟨holds.1.1, holds.1.2.1.1, holds.1.2.1.2⟩, holds.2⟩ extraHeld

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The innermost nested reset block.** The reset block of
`countedCoveredResetNestedHeldReuseKeptRecursive`, whose body runs held steps with no call before
its reuse switch, has `NestedResetSimulation` at its entry facts `ResetPositions` and
`ObjectLocalsBoxed`, any further fact `pre` and `keep`, with its reuse body `reuseJoin.value` under
the join environment that adds `decl` and `reuseJoin`, from `headroom`, at the owned locals
`z :: restOwned`, under the premises of that theorem, for every frame, list of owned locals, list
of open cells, fact `keep` and `pre`, list of guarded locals and steps: that theorem, whose entry
fact is weaker. It is `NestedResetSimulationWith.held` at `extra := True`.
-/
theorem NestedResetSimulation.held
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
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {held : List FVarId} {cost : Nat}
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function
        (fun _ => none) token.fvarId flag.fvarId
        (sw.masked ++ ((guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned))
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        [] (sw.masked ++ owned) decl.value held cost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31) (bounded : 1 + (headroom + cost) < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (guardedReuseFresh : ∀ other ∈ guarded,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)
    {pre : CertiLean.Runtime.State → Prop} :
    NestedResetSimulation program runtime primitives ids.release.projection directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation root (headroom + cost + sw.masked.length) frame
        (sw.origin :: owned)
      outerMasked outerIndices outerSize outerToken outerFlag cells
      (fun source => (ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ pre source)
      keep (.jp decl next) clightTail ((sourceJoins.insert decl).insert reuseJoin) headroom
        (z.fvarId :: restOwned) reuseJoin.value :=
  NestedResetSimulationWith.true_iff.mp
    (NestedResetSimulationWith.held (extra := fun _ _ _ => True)
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
      compatibility argumentsEnvironment header structural switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named
      outerFresh guardedFresh keepWrite keepHeap keepScalar keepUSize constructorIncludes
      setterIncludes objectSetHeader tagHeader setters littleEndian steps literalRefinement
      reuseSwitch reuseTarget reuseParams flagType reference room bounded fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh
      guardedReuseFresh ownedAllocFresh restKept
      (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
      (by unfold KeepsIncrementZero; intros; trivial) (by unfold KeepsDecrement; intros; trivial)
      (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
      (by unfold KeepsScalarStoreExtend; intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      (by intros; trivial))

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A nested reset block whose body reads the fields of a holder and resets it, under a further
entry premise.** The block of `NestedResetSimulation.holder` has `NestedResetSimulationSplit` at
its entry facts `ResetPositions`, `ObjectLocalsBoxed` and `pre`, `keep` and the premise `extra`,
given its reuse body at the premise `bodyExtra`, under the premises of that theorem with `extra`
carried by the field reads (`readsRecursive`) and the inner block (`innerRecursive`), for every
premise `extra` that the steps of `JumpStructuralEnvironment.countedCoveredResetNestedKeptExtra`
keep and every premise `bodyExtra` that the reuse switch of
`LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith` keeps. The proof is that of
`NestedResetSimulation.holder` with `extra` and `bodyExtra` passed along.
-/
theorem NestedResetSimulationSplit.holder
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
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    {extra bodyExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {pre : CertiLean.Runtime.State → Prop}
    (preWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, pre state →
      (∀ other ∈ sw.masked ++ owned, other.name ≠ localId.name) → pre (state.write localId value))
    (preErasure : ∀ {state later : CertiLean.Runtime.State}, pre state →
      later.CountErasure state → pre later)
    {innerBlock : Code .impure} {innerOrigin : FVarId} {innerReleased : List (FVarId × Nat)}
    {innerMasked innerOwned : List FVarId} {innerIndices : List Nat}
    {innerPre : CertiLean.Runtime.State → Prop}
    (readsRecursive :
      ∀ {fact : CertiLean.Runtime.State → Prop},
        (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
            {value : CertiLean.Runtime.Value}, fact state →
          (∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ ((guarded ++ outerToken ::
            outerFlag :: outerMasked) ++ owned)),
            other.name ≠ localId.name) → fact (state.write localId value)) →
        ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)}
          {clightBody : List Clight.Statement},
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
              resultRelation innerBlock clightBody root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ state _ => fact state ∧
                    ResetPositions innerOrigin innerReleased innerMasked innerIndices state ∧
                      innerPre state,
                  extra]) →
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
              resultRelation decl.value clightBody root
              (entryPremises :=
                [CountsReady headroom, fun _ state _ => fact state ∧ pre state, extra]))
    (holderReorder : (sw.masked ++ owned).Perm (innerOrigin :: innerOwned))
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {innerBody : Code .impure} {innerBodyJoins : JoinEnv} {innerBodyHeadroom : Nat}
    {innerBodyHeld : List FVarId}
    (innerBodyValue :
      innerBody = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + innerBodyHeadroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : innerBodyHeld.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm innerBodyHeld)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (guardedReuseFresh : ∀ other ∈ guarded,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (bodyJump : KeepsJump bodyExtra) (bodyPreserve : KeepsPreserveTarget bodyExtra)
    (bodyStore : KeepsScalarStoreExtend bodyExtra)
    (bodyConstructor :
      ∀ {info : CtorInfo} {localId : FVarId} {allocation laterAllocation : BlockAllocation}
        {targetMemory laterMemory : Memory.State}
        {sourceState evaluatedState : CertiLean.Runtime.State}
        {values : List CertiLean.Runtime.Value} {value : CertiLean.Runtime.Value},
        sourceState.allocateConstructor info values = (evaluatedState, value) →
          allocation.Extends laterAllocation →
          (∀ address found, sourceState.heap address = some found →
            address < allocation.sourceNext ∧
              targetMemory.PreservesReservedBlocks
                (fun block => block = allocation.embedding address) laterMemory) →
          (∃ reserved, AllocationStateRelation ids.release.projection reserved allocation
            sourceState targetMemory) →
          (info.usize = 0 → info.ssize < 8 →
            EmbeddedConstructorScalarHeapRelation allocation.embedding sourceState.heap
                targetMemory →
              EmbeddedConstructorScalarHeapRelation laterAllocation.embedding
                ((Runtime.model primitives).write evaluatedState localId value).heap
                laterMemory) →
          bodyExtra allocation sourceState targetMemory →
            bodyExtra laterAllocation
              ((Runtime.model primitives).write evaluatedState localId value) laterMemory)
    (bodySetTag :
      ∀ {tag : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄,
        bodyExtra allocation source memory →
          GeneratedFunctionStateRelation ids.release.projection program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.SetTag (.heap address) tag source later →
          runtime.externalCall (ScalarSetRuntimeLayer.setTagExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, .int (UInt32.ofNat tag)]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ProjectionHeaderClight.signedIntType memory
              (allocation.embedding address) Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
              (.int (UInt32.ofNat tag)) laterMemory →
          bodyExtra allocation later laterMemory)
    (bodyObjectSet :
      ∀ {index : Nat} ⦃allocation : BlockAllocation⦄ ⦃source later : Runtime.State⦄
        ⦃memory laterMemory : Memory.State⦄ ⦃address : SourceAddress⦄ ⦃value : SourceValue⦄
        ⦃targetValue : Value⦄,
        bodyExtra allocation source memory →
          GeneratedFunctionStateRelation ids.release.projection program.composites targetLocals
            allocation source memory →
          CertiLean.Runtime.ObjectSet (.heap address) index value source later →
          EmbeddedValueRelation allocation.embedding value targetValue →
          runtime.externalCall (Clight1.ObjectSet.setterExternal LP64ClightContext.context)
              [.pointer (allocation.embedding address) Offset.zero, constructorNaturalValue index,
                targetValue]
              memory runtime.emptyTrace .undefined laterMemory →
          memory.PreservesReservedBlocks (fun block => block ≠ allocation.embedding address)
              laterMemory →
          Memory.assign program.composites ids.release.projection.objectPointerType memory
              (allocation.embedding address) (Layout.constructorObjectFieldOffset index) .full
              targetValue laterMemory →
          bodyExtra allocation later laterMemory)
    (innerRecursive :
      ∀ {innerFrame : List CertiLean.Runtime.Value}
        {innerCells : List CertiLean.Runtime.Address},
        (∀ cell ∈ innerCells, CertiLean.Runtime.Value.heap cell ∈ innerFrame) →
        ∀ {innerKeep : CertiLean.Runtime.State → Prop},
          (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
              {value : CertiLean.Runtime.Value}, innerKeep state →
            (∀ other ∈ (guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned,
              other.name ≠ localId.name) → innerKeep (state.write localId value)) →
          (∀ {state later : CertiLean.Runtime.State}, innerKeep state →
            (∀ id, later.read id = state.read id) →
            (∀ cell ∈ innerCells, later.heap cell = state.heap cell) → innerKeep later) →
          (∀ {source later : CertiLean.Runtime.State}
              {object value : CertiLean.Runtime.Value} {wordIndex offset : Nat} {type : Expr},
            innerKeep source →
            CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
              source later → innerKeep later) →
          (∀ {source later : CertiLean.Runtime.State}
              {object value : CertiLean.Runtime.Value} {index : Nat}, innerKeep source →
            CertiLean.Runtime.USizeSet object index value source later → innerKeep later) →
          ∀ {innerContinuation : ClightSemantics.Continuation (clightModel program runtime)}
            {innerTail : List Clight.Statement},
            NestedResetSimulationSplit program runtime primitives ids.release.projection
              directContext
              lowered functionContinuation innerContinuation targetLocals rootAllocation reserved
              rootMemory (sourceJoins.insert decl) sourceResult resultRelation root headroom
                innerFrame
              (innerOrigin :: innerOwned) sw.masked indices sw.size token.fvarId flag.fvarId
                innerCells
              (fun state => (ResetPositions innerOrigin innerReleased innerMasked innerIndices
                state ∧ ObjectLocalsBoxed directContext (innerMasked ++ innerOwned) state) ∧
                  innerPre state)
              innerKeep innerBlock innerTail innerBodyJoins innerBodyHeadroom innerBodyHeld
              innerBody extra bodyExtra) :
    NestedResetSimulationSplit program runtime primitives ids.release.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory sourceJoins sourceResult resultRelation root (headroom + sw.masked.length) frame
      (sw.origin :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells
      (fun source => (ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ pre source)
      keep (.jp decl next) clightTail (innerBodyJoins.insert reuseJoin) innerBodyHeadroom (z.fvarId
        :: restOwned)
      reuseJoin.value extra bodyExtra := by
  subst innerBodyValue
  intro reuseBodyRecursive
  have inHeld : ∀ {other : FVarId}, other ∈ sw.masked ++ owned → other ∈
      token.fvarId :: flag.fvarId :: (sw.masked ++ ((guarded ++ outerToken :: outerFlag ::
        outerMasked) ++ owned)) := fun member =>
    List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| (List.mem_append.mp member).elim
      (List.mem_append_left _) fun member =>
        List.mem_append_right _ (List.mem_append_right _ member)
  have inMasked : ∀ {other : FVarId}, other ∈ sw.masked → other ∈
      token.fvarId :: flag.fvarId :: (sw.masked ++ ((guarded ++ outerToken :: outerFlag ::
        outerMasked) ++ owned)) := fun member =>
    inHeld (List.mem_append_left _ member)
  have inOwned : ∀ {other : FVarId}, other ∈ owned → other ∈
      token.fvarId :: flag.fvarId :: (sw.masked ++ ((guarded ++ outerToken :: outerFlag ::
        outerMasked) ++ owned)) := fun member =>
    inHeld (List.mem_append_right _ member)
  have inGuarded : ∀ {other : FVarId}, other ∈ guarded → other ∈
      token.fvarId :: flag.fvarId :: (sw.masked ++ ((guarded ++ outerToken :: outerFlag ::
        outerMasked) ++ owned)) := fun member =>
    List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_append_right _ <|
      List.mem_append_left _ (List.mem_append_left _ member)
  have inOuter : ∀ {other : FVarId}, other ∈ outerToken :: outerFlag :: outerMasked → other ∈
      token.fvarId :: flag.fvarId :: (sw.masked ++ ((guarded ++ outerToken :: outerFlag ::
        outerMasked) ++ owned)) := fun member =>
    List.mem_cons_of_mem _ <| List.mem_cons_of_mem _ <| List.mem_append_right _ <|
      List.mem_append_left _ (List.mem_append_right _ member)
  have widen : ∀ {other : FVarId}, other ∈ sw.masked ++ owned →
      other ∈ sw.masked ++ sw.origin :: owned := fun member =>
    (List.mem_append.mp member).elim (List.mem_append_left _) fun member =>
      List.mem_append_right _ (List.mem_cons_of_mem _ member)
  have namedFast : ∀ {cell : CertiLean.Runtime.Address}, ∀ other ∈ cell :: cells,
      CertiLean.Runtime.Value.heap other ∈ CertiLean.Runtime.Value.heap cell :: frame :=
    fun other member => by
      rcases List.mem_cons.mp member with rfl | member
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (named other member)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
  exact JumpStructuralEnvironment.countedCoveredResetNestedKeptExtra (keep := fun state => pre state
    ∧ keep state)
    (guarded := guarded ++ (sw.masked ++ owned)) projection_eq certificate
    composites_eq includes decrementRefinement checkedProgramInput directTarget exclusive
    objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
    argumentsEnvironment header structural switch params typed declarationType discriminantType
    releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named outerFresh
    (fun other member => (List.mem_append.mp member).elim (guardedFresh other) fun member =>
      ⟨checkFresh other member, tokenFresh other (widen member), flagFresh other (widen member),
        fun pair inside => (releasedFresh pair inside).2 other (widen member)⟩)
    (fun kept fresh =>
      ⟨preWrite kept.1 fun other member => fresh other (List.mem_append_right _ member),
        keepWrite kept.2 fun other member => fresh other (List.mem_append_left _ member)⟩)
    (fun kept erasure heaps =>
      ⟨preErasure kept.1 erasure, keepHeap kept.2 erasure.read heaps⟩)
    extraLetAssign extraJump extraIncrement extraDecrement extraRelease extraPreserve
    (fun cell =>
    (by
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located counts holds
        extraHeld
      refine readsRecursive (bodyContinuation := bodyContinuation)
        (clightBody := bodyLowering.lowering.clightJoins)
        (fact := fun state => ResetReuseEntryHeldCells directContext (.heap cell :: frame)
          (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId (cell :: cells)
            state ∧
            ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell state ∧
              keep state)
        (fun kept fresh =>
          ⟨kept.1.writeFresh (fun other member => fresh other (inHeld member))
              (fun other member => fresh other (inMasked member)) (fresh _ List.mem_cons_self)
              (fresh _ (List.mem_cons_of_mem _ List.mem_cons_self)),
            kept.2.1.write fun other member => fresh other (inOuter member),
            keepWrite kept.2.2 fun other member => fresh other (inGuarded member)⟩) ?_
        valid avoids below unreserved located counts
        ⟨⟨holds.1, holds.2.1, holds.2.2.2⟩, holds.2.2.1⟩ extraHeld
      intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld typedState
      obtain ⟨entry, positions, boxed⟩ := holds.1.1.nestedEntry namedFast
        (typedState.objectLocalsBoxed (owned := sw.masked ++ owned)) holds.2.1 holderReorder
      exact innerRecursive (innerFrame := (.heap cell :: frame)) (innerCells := (cell :: cells))
        namedFast
        (innerKeep := fun state => ResetOuterFast outerMasked outerIndices outerSize outerToken
          outerFlag cell state ∧ keep state)
        (fun kept fresh =>
          ⟨kept.1.write fun other member => fresh other (List.mem_append_left _
            (List.mem_append_right _ member)),
            keepWrite kept.2 fun other member =>
              fresh other (List.mem_append_left _ (List.mem_append_left _ member))⟩)
        (fun kept reads heaps =>
          ⟨kept.1.of_reads (fun id _ => reads id) (heaps _ List.mem_cons_self),
            keepHeap kept.2 reads fun other member => heaps other (List.mem_cons_of_mem _ member)⟩)
        (fun kept step => ⟨kept.1.scalarSet step, keepScalar kept.2 step⟩)
        (fun kept step => ⟨kept.1.usizeSet step, keepUSize kept.2 step⟩)
        (innerContinuation := bodyContinuation) (innerTail := bodyLowering.lowering.clightJoins)
        (fun {innerBodyContinuation} same {innerSurface innerInitial innerFinal innerBodies}
            innerLowering =>
        LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith
          (extra := bodyExtra) (frame := (.heap cell :: frame))
          (cells := (cell :: cells)) (held := innerBodyHeld) (masked := sw.masked)
          (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
          (keep := fun state => ResetOuterFast outerMasked outerIndices outerSize outerToken
            outerFlag cell state ∧ keep state)
          (guarded := guarded ++ outerToken :: outerFlag :: outerMasked)
          (bodyKeep := fun state =>
            ResetOuterFast outerMasked outerIndices outerSize outerToken outerFlag cell state ∧
              keep state)
          constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
          littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
          reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
          storedPositions fastReorder zFresh (fun other member => by
            rcases List.mem_cons.mp member with rfl | member
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (named other member))
          (fun other member => (List.mem_append.mp member).elim
            (fun member => (guardedReuseFresh other member).1)
            (fun member => (reuseFresh other member).1))
          (fun kept fresh =>
            ⟨kept.1.write fun other member => fresh other (List.mem_append_right _ member),
              keepWrite kept.2 fun other member => fresh other (List.mem_append_left _ member)⟩)
          (fun kept reads heaps =>
            ⟨kept.1.of_reads (fun id _ => reads id) (heaps _ List.mem_cons_self),
              keepHeap kept.2 reads fun other member => heaps other (List.mem_cons_of_mem _
                member)⟩)
          (fun kept step => ⟨kept.1.scalarSet step, keepScalar kept.2 step⟩)
          (fun kept step => ⟨kept.1.usizeSet step, keepUSize kept.2 step⟩)
          (fun kept _ =>
            ⟨kept.1.write fun other member => (reuseFresh other member).2,
              keepWrite kept.2 fun other member => (guardedReuseFresh other member).2⟩)
          bodyPreserve @bodySetTag @bodyObjectSet bodyConstructor bodyStore bodyJump
          (fun {reuseContinuation} reuseSame {reuseSurface reuseInitial reuseFinal reuseBodies}
              reuseLowering => by
            intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
            exact reuseBodyRecursive (reuseSame.trans (same.trans callContinuation_eq))
              reuseLowering valid avoids below unreserved located counts
                ⟨holds.2.1.entry holds.1, holds.2.2⟩ extraHeld))
        valid avoids below unreserved located counts ⟨⟨entry, ⟨positions, boxed⟩, holds.2.2⟩,
          holds.1.2⟩ extraHeld typedState))
    (by
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering valid avoids below unreserved _ _ _ _ _ located counts holds
        extraHeld
      refine readsRecursive (bodyContinuation := bodyContinuation)
        (clightBody := bodyLowering.lowering.clightJoins)
        (fact := fun state => ResetReuseEntryHeldCells directContext frame
          (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId cells state ∧
            ResetOuterSlow directContext owned outerFlag state ∧ keep state)
        (fun kept fresh =>
          ⟨kept.1.writeFresh (fun other member => fresh other (inHeld member))
              (fun other member => fresh other (inMasked member)) (fresh _ List.mem_cons_self)
              (fresh _ (List.mem_cons_of_mem _ List.mem_cons_self)),
            kept.2.1.write fun other inside => by
              rcases List.mem_cons.mp inside with rfl | inside
              · exact fresh _ (inOuter (List.mem_cons_of_mem _ List.mem_cons_self))
              · exact fresh other (inOwned inside),
            keepWrite kept.2.2 fun other member => fresh other (inGuarded member)⟩) ?_
        valid avoids below unreserved located counts
        ⟨⟨holds.1, holds.2.1, holds.2.2.2⟩, holds.2.2.1⟩ extraHeld
      intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld typedState
      obtain ⟨entry, positions, boxed⟩ := holds.1.1.nestedEntry named
        (typedState.objectLocalsBoxed (owned := sw.masked ++ owned)) holds.2.1 holderReorder
      exact innerRecursive (innerFrame := frame) (innerCells := cells) named
        (innerKeep := fun state => ResetOuterSlow directContext owned outerFlag state ∧ keep state)
        (fun kept fresh =>
          ⟨kept.1.write fun other inside => by
              rcases List.mem_cons.mp inside with rfl | inside
              · exact fresh _ (List.mem_append_left _
                  (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              · exact fresh other (List.mem_append_right _ inside),
            keepWrite kept.2 fun other member =>
              fresh other (List.mem_append_left _ (List.mem_append_left _ member))⟩)
        (fun kept reads heaps => ⟨kept.1.of_reads reads, keepHeap kept.2 reads heaps⟩)
        (fun kept step =>
          ⟨kept.1.of_reads (CertiLean.Runtime.ScalarSet.preserves_read step),
            keepScalar kept.2 step⟩)
        (fun kept step =>
          ⟨kept.1.of_reads (CertiLean.Runtime.USizeSet.preserves_read step),
            keepUSize kept.2 step⟩)
        (innerContinuation := bodyContinuation) (innerTail := bodyLowering.lowering.clightJoins)
        (fun {innerBodyContinuation} same {innerSurface innerInitial innerFinal innerBodies}
            innerLowering =>
        LocatedEntryRelation.countedHeldReuseJoinKeptRecursiveWith
          (extra := bodyExtra) (frame := frame)
          (cells := cells) (held := innerBodyHeld) (masked := sw.masked)
          (indices := indices) (size := sw.size) (token := token.fvarId) (flag := flag.fvarId)
          (keep := fun state => ResetOuterSlow directContext owned outerFlag state ∧ keep state)
          (guarded := guarded ++ outerFlag :: owned)
          (bodyKeep := fun state =>
            ResetOuterSlow directContext (z.fvarId :: owned) outerFlag state ∧ keep state)
          constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
          littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams flagType
          reference room fits consumedArgs consumedTypes slowReorder allocFresh keptPairs
          storedPositions fastReorder zFresh named
          (fun other member => by
            rcases List.mem_append.mp member with member | member
            · exact (guardedReuseFresh other member).1
            rcases List.mem_cons.mp member with rfl | member
            · exact (reuseFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
            · exact ownedAllocFresh other member)
          (fun kept fresh =>
            ⟨kept.1.write fun other member => fresh other (List.mem_append_right _ member),
              keepWrite kept.2 fun other member => fresh other (List.mem_append_left _ member)⟩)
          (fun kept reads heaps => ⟨kept.1.of_reads reads, keepHeap kept.2 reads heaps⟩)
          (fun kept step =>
            ⟨kept.1.of_reads (CertiLean.Runtime.ScalarSet.preserves_read step),
              keepScalar kept.2 step⟩)
          (fun kept step =>
            ⟨kept.1.of_reads (CertiLean.Runtime.USizeSet.preserves_read step),
              keepUSize kept.2 step⟩)
          (fun kept _ =>
            ⟨kept.1.bind (reuseFresh _ (List.mem_cons_of_mem _ List.mem_cons_self)).2,
              keepWrite kept.2 fun other member => (guardedReuseFresh other member).2⟩)
          bodyPreserve @bodySetTag @bodyObjectSet bodyConstructor bodyStore bodyJump
          (fun {reuseContinuation} reuseSame {reuseSurface reuseInitial reuseFinal reuseBodies}
              reuseLowering => by
            intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
            exact reuseBodyRecursive (reuseSame.trans (same.trans callContinuation_eq))
              reuseLowering valid avoids below unreserved located counts
                ⟨holds.2.1.entry holds.1 fun id member => by
                  rcases List.mem_cons.mp member with rfl | member
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (restKept id member), holds.2.2⟩
                  extraHeld))
        valid avoids below unreserved located counts ⟨⟨entry, ⟨positions, boxed⟩, holds.2.2⟩,
          holds.1.2⟩ extraHeld typedState)
    valid avoids below unreserved located counts
    ⟨⟨holds.1.1, holds.1.2.1.1, holds.1.2.1.2⟩, holds.1.2.2, holds.2⟩ extraHeld

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A nested reset block whose body reads the fields of a holder and resets it.** The reset block
`jp resetjp t f := body; next` of `countedCoveredResetNestedKeptRecursive`, in the body of an
enclosing reset block, whose body `decl.value` reads the fields of a holder `h` (`readsRecursive`)
and then runs a reset block `innerBlock` of `h`, whose reuse body `innerBody` is the reuse switch
`jp reusejp z := reuseJoin.value; cases f ...` of this block on its flag `f` and token `t`
(`innerBodyValue`), has `NestedResetSimulation` from `headroom + masked.length` at its entry facts
`ResetPositions`, `ObjectLocalsBoxed` and `pre`, and `keep`, with its reuse body `reuseJoin.value`
under the join environment of the inner reuse body with `reuseJoin`, from `innerBodyHeadroom`, at
the owned locals `z :: restOwned`, for every frame, list of owned locals, list `cells` of open
reuse cells, each named by a frame value, fact `keep` with the premises of
`countedCoveredResetNestedHeldReuseKeptRecursive`, fact `pre` that each write of a local named by
no local of `masked ++ owned` keeps and each count erasure keeps (`preWrite`, `preErasure`), when:

* the reads `readsRecursive` give, for every fact `fact` that each write of a local named by none
  of `t`, `f`, the locals of `masked`, the guarded locals, the enclosing token and flag, the
  enclosing field locals and the owned locals keeps, a simulation of `decl.value` at `fact` and
  `pre` from one of `innerBlock` at `fact`, the positions `ResetPositions h released' masked'
  indices'` of the inner block and the fact `innerPre`, from `headroom`;
* `masked ++ owned` is `h :: owned'` up to order (`holderReorder`);
* the inner block has `NestedResetSimulation` from `headroom` at the entry fact of this block's
  body with the owned locals `h :: owned'`, its facts `ResetPositions`, `ObjectLocalsBoxed` and
  `innerPre`, with its reuse body `innerBody` under `innerBodyJoins`, from `innerBodyHeadroom`, at
  the owned locals `innerBodyHeld`, for every frame, list of open cells named by it and fact that
  the writes of locals named by none of the guarded locals, the enclosing token, flag and field
  locals and the owned locals keep, and the steps that keep all reads and the objects at those cells
  and the scalar and machine-word stores keep (`innerRecursive`);
* the reuse switch of this block on `innerBodyHeld` has the premises of
  `LocatedEntryRelation.countedHeldReuseJoinKeptRecursive` (`reuseSwitch` to `zFresh`), no local of
  the enclosing token, flag and field locals or of the guarded locals has the name of its new local
  or of `z`, no owned local the name of its new local, and its kept locals are owned
  (`reuseFresh`, `guardedReuseFresh`, `ownedAllocFresh`, `restKept`).

On the fast arm of this block the inner block runs at the frame and the open cells with the reuse
cell of this block and keeps `ResetOuterFast` and `keep`; on the slow arm it keeps `ResetOuterSlow`
and `keep`. Its reuse body, the reuse switch of this block, is
`LocatedEntryRelation.countedHeldReuseJoinKeptRecursive` on that arm, whose body enters the reuse
body of this block by `ResetOuterFast.entry` or `ResetOuterSlow.entry`. With
`NestedResetSimulation.held` for the innermost block, the theorem applies at every depth. It is
`NestedResetSimulationSplit.holder` at `extra := True` and `bodyExtra := True`.
-/
theorem NestedResetSimulation.holder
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
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {headroom : Nat}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {cells : List CertiLean.Runtime.Address}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    (named : ∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame)
    {outerMasked : List FVarId} {outerIndices : List Nat} {outerSize : Nat}
    {outerToken outerFlag : FVarId}
    (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    {keep : CertiLean.Runtime.State → Prop} {guarded : List FVarId}
    (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, keep state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value))
    (keepHeap : ∀ {state later : CertiLean.Runtime.State}, keep state →
      (∀ id, later.read id = state.read id) →
      (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later)
    (keepScalar :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {wordIndex offset : Nat} {type : Expr}, keep source →
        CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
          source later → keep later)
    (keepUSize :
      ∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
        {index : Nat}, keep source →
        CertiLean.Runtime.USizeSet object index value source later → keep later)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {pre : CertiLean.Runtime.State → Prop}
    (preWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, pre state →
      (∀ other ∈ sw.masked ++ owned, other.name ≠ localId.name) → pre (state.write localId value))
    (preErasure : ∀ {state later : CertiLean.Runtime.State}, pre state →
      later.CountErasure state → pre later)
    {innerBlock : Code .impure} {innerOrigin : FVarId} {innerReleased : List (FVarId × Nat)}
    {innerMasked innerOwned : List FVarId} {innerIndices : List Nat}
    {innerPre : CertiLean.Runtime.State → Prop}
    (readsRecursive :
      ∀ {fact : CertiLean.Runtime.State → Prop},
        (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
            {value : CertiLean.Runtime.Value}, fact state →
          (∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ ((guarded ++ outerToken ::
            outerFlag :: outerMasked) ++ owned)),
            other.name ≠ localId.name) → fact (state.write localId value)) →
        ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)}
          {clightBody : List Clight.Statement},
          CountedLocatedRecursiveWith program runtime primitives ids.release.projection
              directContext lowered functionContinuation bodyContinuation targetLocals
              rootAllocation reserved rootMemory (sourceJoins.insert decl) sourceResult
              resultRelation headroom
              (fun state => fact state ∧
                ResetPositions innerOrigin innerReleased innerMasked innerIndices state ∧
                  innerPre state)
              innerBlock root clightBody →
            CountedLocatedRecursiveWith program runtime primitives ids.release.projection
              directContext lowered functionContinuation bodyContinuation targetLocals
              rootAllocation reserved rootMemory (sourceJoins.insert decl) sourceResult
              resultRelation headroom (fun state => fact state ∧ pre state) decl.value root
              clightBody)
    (holderReorder : (sw.masked ++ owned).Perm (innerOrigin :: innerOwned))
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {innerBody : Code .impure} {innerBodyJoins : JoinEnv} {innerBodyHeadroom : Nat}
    {innerBodyHeld : List FVarId}
    (innerBodyValue :
      innerBody = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + innerBodyHeadroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : innerBodyHeld.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm innerBodyHeld)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (guardedReuseFresh : ∀ other ∈ guarded,
      other.name ≠ rsw.alloc.fvarId.name ∧ other.name ≠ z.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ owned, other.name ≠ rsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ restOwned, id ∈ owned)
    (innerRecursive :
      ∀ {innerFrame : List CertiLean.Runtime.Value}
        {innerCells : List CertiLean.Runtime.Address},
        (∀ cell ∈ innerCells, CertiLean.Runtime.Value.heap cell ∈ innerFrame) →
        ∀ {innerKeep : CertiLean.Runtime.State → Prop},
          (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
              {value : CertiLean.Runtime.Value}, innerKeep state →
            (∀ other ∈ (guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned,
              other.name ≠ localId.name) → innerKeep (state.write localId value)) →
          (∀ {state later : CertiLean.Runtime.State}, innerKeep state →
            (∀ id, later.read id = state.read id) →
            (∀ cell ∈ innerCells, later.heap cell = state.heap cell) → innerKeep later) →
          (∀ {source later : CertiLean.Runtime.State}
              {object value : CertiLean.Runtime.Value} {wordIndex offset : Nat} {type : Expr},
            innerKeep source →
            CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
              source later → innerKeep later) →
          (∀ {source later : CertiLean.Runtime.State}
              {object value : CertiLean.Runtime.Value} {index : Nat}, innerKeep source →
            CertiLean.Runtime.USizeSet object index value source later → innerKeep later) →
          ∀ {innerContinuation : ClightSemantics.Continuation (clightModel program runtime)}
            {innerTail : List Clight.Statement},
            NestedResetSimulation program runtime primitives ids.release.projection directContext
              lowered functionContinuation innerContinuation targetLocals rootAllocation reserved
              rootMemory (sourceJoins.insert decl) sourceResult resultRelation root headroom
                innerFrame
              (innerOrigin :: innerOwned) sw.masked indices sw.size token.fvarId flag.fvarId
                innerCells
              (fun state => (ResetPositions innerOrigin innerReleased innerMasked innerIndices
                state ∧ ObjectLocalsBoxed directContext (innerMasked ++ innerOwned) state) ∧
                  innerPre state)
              innerKeep innerBlock innerTail innerBodyJoins innerBodyHeadroom innerBodyHeld
              innerBody) :
    NestedResetSimulation program runtime primitives ids.release.projection directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation reserved
      rootMemory sourceJoins sourceResult resultRelation root (headroom + sw.masked.length) frame
      (sw.origin :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells
      (fun source => (ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧ pre source)
      keep (.jp decl next) clightTail (innerBodyJoins.insert reuseJoin) innerBodyHeadroom (z.fvarId
        :: restOwned)
      reuseJoin.value :=
  NestedResetSimulationWith.true_iff.mp
    (NestedResetSimulationSplit.holder (extra := fun _ _ _ => True)
      (bodyExtra := fun _ _ _ => True)
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
      compatibility argumentsEnvironment header structural switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct named
      outerFresh guardedFresh keepWrite keepHeap keepScalar keepUSize constructorIncludes
      setterIncludes objectSetHeader tagHeader setters littleEndian preWrite preErasure
      (fun {_} write {_ _} inner => LocatedRecursiveWith.withTrue_iff.mpr
        (readsRecursive write (LocatedRecursiveWith.withTrue_iff.mp inner)))
      holderReorder innerBodyValue reuseSwitch reuseTarget reuseParams flagType reference room fits
      consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
      reuseFresh guardedReuseFresh ownedAllocFresh restKept
      (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
      (by unfold KeepsIncrementZero; intros; trivial) (by unfold KeepsDecrement; intros; trivial)
      (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
      (by unfold KeepsJump; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
      (by unfold KeepsScalarStoreExtend; intros; trivial)
      (by intros; trivial) (by intros; trivial) (by intros; trivial)
      fun {_ _} named {_} write heap scalar usize {_ _} =>
        NestedResetSimulationWith.true_iff.mpr
          (innerRecursive named write heap scalar usize))

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Field reads of a holder before a nested reset block.** The field reads `lets` of
`LocatedEntryRelation.countedHolderFieldsReadsRecursive` that bind no name of a local of `guarded`
(`fresh`) give the field reads premise `readsRecursive` of `NestedResetSimulation.holder` at the
fact `HolderFields x count ∧ innerPre` and the inner fact `innerPre`, for every fact `innerPre`
that the write of each of `lets` keeps (`innerWrite`): for every fact `fact` that each write of a
local named by no local of `guarded` keeps, a counted simulation of `next` at `fact`,
`ResetPositions x released' masked' indices'` and `innerPre` extends to one of `lets` followed by
`next` at `fact`, `HolderFields x count` and `innerPre`, for every program, runtime, context, list
of `let`s, list of locals, headroom, continuation and Clight tail. At a nested block of depth three
`innerPre` is the `HolderFields` of the next holder, which the reads of `x` do not bind; `True` is
an instance at every depth.
-/
theorem LocatedEntryRelation.countedHolderFieldsReadsGuarded
    {x : FVarId} {lets : List (LetDecl .impure)} {next : Code .impure}
    {pairs released' : List (FVarId × Nat)} {masked' : List FVarId} {indices' : List Nat}
    {count : Nat}
    (reads : HolderReads x lets pairs [] [] released' masked' indices')
    (nonempty : lets ≠ [])
    (positions : (pairs.map Prod.snd).Perm (List.range count))
    {program : CheckedProgram}
    {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {root : Option LexicalRoot}
    (projection_eq : projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq :
      program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {headroom : Nat} {guarded : List FVarId}
    (fresh : ∀ declaration ∈ lets, ∀ other ∈ guarded, other.name ≠ declaration.fvarId.name)
    {innerPre : CertiLean.Runtime.State → Prop}
    (innerWrite : ∀ declaration ∈ lets, ∀ {state : CertiLean.Runtime.State}
        {value : CertiLean.Runtime.Value}, innerPre state →
      innerPre (state.write declaration.fvarId value))
    {fact : CertiLean.Runtime.State → Prop}
    (keepWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, fact state →
      (∀ other ∈ guarded, other.name ≠ localId.name) → fact (state.write localId value))
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {clightTail : List Clight.Statement}
    (nextRecursive :
      CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation headroom
        (fun state => fact state ∧ ResetPositions x released' masked' indices' state ∧
          innerPre state)
        next root clightTail) :
    CountedLocatedRecursiveWith program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation headroom
      (fun state => fact state ∧ HolderFields x count state ∧ innerPre state)
      (lets.foldr (fun declaration code => .let declaration code) next) root clightTail := by
  subst projection_eq
  refine CountedLocatedRecursiveWith.of_exists (index := Unit)
    (facts := fun _ state => (fact state ∧ innerPre state) ∧ HolderFields x count state)
    (fun _ holds => ⟨(), ⟨holds.1, holds.2.2⟩, holds.2.1⟩) fun _ => ?_
  exact LocatedEntryRelation.countedHolderFieldsReadsRecursive reads nonempty positions
    certificate composites_eq functionNames compatibility
    (fun declaration member {_} {_} holds => ⟨keepWrite holds.1 fun other inside =>
      fresh declaration member other inside, innerWrite declaration member holds.2⟩)
    (CountedLocatedRecursiveWith.of_exists (index := Unit)
      (facts := fun _ state =>
        fact state ∧ ResetPositions x released' masked' indices' state ∧ innerPre state)
      (fun _ holds => ⟨(), holds.1.1, holds.2, holds.1.2⟩) fun _ => nextRecursive)

namespace JumpStructuralEnvironment

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block whose body resets a field local, at every nesting depth.** The reset block
`jp resetjp t f := (lets; innerBlock); next` of `countedCoveredResetHolderHeldJoinWith`, whose inner
reset block `innerBlock` of the holder `h` is any block with `NestedResetSimulationSplit` at the
entry fact of the body of `resetjp` at the owned locals `h :: owned'` (`innerRecursive`), from
`innerHeadroom`, with its facts `ResetPositions`, `ObjectLocalsBoxed` and `innerPre`, the fact
`True`, the premise `extra` and its reuse body `body` under `bodyJoins` from `bodyHeadroom` at the
owned locals `bodyHeld` under `bodyExtra` (`bodyRecursive`): the join declaration has a counted
simulation under `CountsReady` from `innerHeadroom + masked.length`, the fact of
`countedCoveredResetHolderJoinRecursive` and `extra`, when the field reads `readsRecursive` extend a
simulation of `innerBlock` at the entry fact, the positions of the inner block and `innerPre` to one
of the `let`s at the entry fact and a fact `pre`, which each write of a local named by none of the
owned locals `preGuarded` and each count erasure keep (`preWrite`, `preErasure`), for every frame,
lists of owned locals, lists of field indices, `pre`, `extra`, `bodyExtra` and inner block. With
`NestedResetSimulationWith.held` and `NestedResetSimulationSplit.holder` for `innerRecursive`, it
covers every nesting depth; `pre` is `HolderFields h count` at `[h]` (`HolderFields.write`,
`HolderFields.of_countErasure`) for a block of depth two, and the `HolderFields` of each holder
below it at deeper blocks.

It is `countedCoveredResetEntryCellsErasedExtra` at no open cell, keeping `pre`, whose body is
`readsRecursive` of the inner block, entered by `ResetReuseEntryHeldCells.nestedEntry`.
-/
theorem countedCoveredResetHolderNestedJoinWith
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
    {ids : DataRuntimeHeaderClight.Identifiers}
    {functionDeclaration : Decl .impure}
    {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {extra bodyExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (includes : RefCountRuntimeLayer.Includes runtime)
    (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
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
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (argumentsEnvironment :
      ErasedLetProgramEnvironment certified program
        runtime functionDeclaration directContext lowered.function)
    (header :
      Clight1.BoxHeader.HeaderBoundaryCertificate
        LP64ClightContext.context runtimeHeader)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (params : decl.params.toList = [token, flag])
    (typed : Source.Ownership.resetArmsTyped next = true)
    (declarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        next = .let declaration rest → declaration.type = ImpureType.uint8)
    (discriminantType : directContext.localType sw.check = some ImpureType.uint8)
    (releasedFresh : ∀ pair ∈ sw.released, sw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ pair.1.name)
    (checkReleased : ∀ pair ∈ sw.released, pair.1.name ≠ sw.check.name)
    (checkFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ sw.check.name)
    (tokenFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ token.fvarId.name)
    (flagFresh : ∀ other ∈ sw.masked ++ sw.origin :: owned, other.name ≠ flag.fvarId.name)
    (distinct : token.fvarId.name ≠ flag.fvarId.name)
    {innerBlock : Code .impure} {innerOrigin : FVarId} {innerReleased : List (FVarId × Nat)}
    {innerMasked innerOwned : List FVarId} {innerIndices : List Nat}
    {innerPre : CertiLean.Runtime.State → Prop}
    {lets : List (LetDecl .impure)}
    (value : decl.value = lets.foldr (fun declaration code => .let declaration code) innerBlock)
    (holderReorder : (sw.masked ++ owned).Perm (innerOrigin :: innerOwned))
    {pre : CertiLean.Runtime.State → Prop} {preGuarded : List FVarId}
    (preGuardedOwned : ∀ other ∈ preGuarded, other ∈ sw.masked ++ owned)
    (preWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, pre state →
      (∀ other ∈ preGuarded, other.name ≠ localId.name) → pre (state.write localId value))
    (preErasure : ∀ {state later : CertiLean.Runtime.State}, pre state →
      later.CountErasure state → pre later)
    {innerHeadroom : Nat} {bodyJoins : JoinEnv} {bodyHeadroom : Nat} {bodyHeld : List FVarId}
    {body : Code .impure}
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (readsRecursive :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {clightBody : List Clight.Statement},
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives ids.release.projection directContext lowered functionContinuation
            bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
            resultRelation innerBlock clightBody root
            (entryPremises :=
              [CountsReady innerHeadroom,
                fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                  (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId []
                  sourceState ∧
                  ResetPositions innerOrigin innerReleased innerMasked innerIndices
                    sourceState ∧ innerPre sourceState,
                extra]) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives ids.release.projection directContext lowered functionContinuation
            bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
            resultRelation (lets.foldr (fun declaration code => .let declaration code)
              innerBlock) clightBody root
            (entryPremises :=
              [CountsReady innerHeadroom,
                fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                  (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId []
                  sourceState ∧ pre sourceState,
                extra]))
    (innerRecursive :
      ∀ {innerContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {innerTail : List Clight.Statement},
        NestedResetSimulationSplit program runtime primitives ids.release.projection
          directContext lowered functionContinuation innerContinuation targetLocals rootAllocation
          reserved rootMemory (sourceJoins.insert decl) sourceResult resultRelation root
          innerHeadroom frame (innerOrigin :: innerOwned) sw.masked indices sw.size token.fvarId
          flag.fvarId []
          (fun state => (ResetPositions innerOrigin innerReleased innerMasked innerIndices state ∧
            ObjectLocalsBoxed directContext (innerMasked ++ innerOwned) state) ∧ innerPre state)
          (fun _ => True) innerBlock innerTail bodyJoins bodyHeadroom bodyHeld body extra
          bodyExtra)
    (bodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context body surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation bodyJoins sourceResult resultRelation
              body bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady bodyHeadroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame bodyHeld
                    sw.masked indices sw.size token.fvarId flag.fvarId [] sourceState,
                  bodyExtra])) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.jp decl next)
      clightTail root
      (entryPremises :=
        [CountsReady (innerHeadroom + sw.masked.length),
          fun _ source _ => (CoveredFact frame (sw.origin :: owned) source ∧
            ResetPositions sw.origin sw.released sw.masked indices source ∧
            ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧
            pre source,
          extra]) := by
  have wide : ∀ other ∈ preGuarded, other ∈ sw.masked ++ sw.origin :: owned := by
    intro other member
    rcases List.mem_append.mp (preGuardedOwned other member) with member | member
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ member)
  have general := JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedExtra (cells := [])
    (clightTail := clightTail) (headroom := innerHeadroom)
    projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
    (fun _ member => absurd member List.not_mem_nil)
    (keep := pre) (guarded := preGuarded)
    (fun other member => ⟨checkFresh _ (preGuardedOwned other member),
      tokenFresh _ (wide other member), flagFresh _ (wide other member),
      fun pair released => (releasedFresh pair released).2 _ (wide other member)⟩)
    preWrite (fun holds erasure _ => preErasure holds erasure)
    extraLetAssign extraJump extraIncrement extraDecrement extraRelease extraPreserve
    (by
      rw [value]
      intro bodyContinuation callContinuation_eq _ _ _ _ bodyLowering
      have nested := innerRecursive (innerContinuation := bodyContinuation)
        (innerTail := bodyLowering.lowering.clightJoins) fun {_} same {_ _ _ _} lowering => by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld
          exact bodyRecursive (same.trans callContinuation_eq) lowering valid avoids below
            unreserved located counts holds.1 extraHeld
      have reads := readsRecursive (bodyContinuation := bodyContinuation)
        (clightBody := bodyLowering.lowering.clightJoins) (by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds extraHeld typedState
          obtain ⟨entry, positions, boxed⟩ := holds.1.nestedEntry
            (fun _ member => absurd member List.not_mem_nil) typedState.objectLocalsBoxed
            holds.2.1 holderReorder
          exact nested valid avoids below unreserved located counts
            ⟨⟨entry, ⟨positions, boxed⟩, holds.2.2⟩, trivial⟩ extraHeld typedState)
      intro valid avoids below unreserved _ _ _ _ _ located counts holds held
      exact reads valid avoids below unreserved located counts ⟨holds.1, holds.2.1⟩ held)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds held
  exact general valid avoids below unreserved located counts
    ⟨⟨ResetCellsFact.nil_iff.mpr holds.1.1, fun _ _ => holds.1.2.1, holds.1.2.2⟩, holds.2⟩ held

/-- `HolderFields h count` at the guarded locals `[h]` is an instance of the premises `preWrite` and
`preErasure` of `countedCoveredResetHolderNestedJoinWith`, for every local and count. -/
example (h : FVarId) (count : Nat) :
    (∀ {state : CertiLean.Runtime.State} {localId : FVarId} {value : CertiLean.Runtime.Value},
      HolderFields h count state → (∀ other ∈ [h], other.name ≠ localId.name) →
        HolderFields h count (state.write localId value)) ∧
    (∀ {state later : CertiLean.Runtime.State}, HolderFields h count state →
      later.CountErasure state → HolderFields h count later) :=
  ⟨fun holds fresh => holds.write (fresh _ List.mem_cons_self),
    fun holds erasure => holds.of_countErasure erasure⟩

end JumpStructuralEnvironment

end CertiLean.CompCert.V318.Concrete.Runtime
