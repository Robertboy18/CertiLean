/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Cases.Switch

/-!
# A `switch` on a byte with arms that declare join points, before any Clight tail

`LocatedEntryRelation.scalarSwitchSimulationSelected` (`Cases/Switch.lean`) is the step for a
`cases` on a `uint8_t` local that the emitter lowers to a C `switch`, when nothing follows it. A
`cases` is one Clight statement, so the statements after it only extend its continuation:

* `LocatedEntryRelation.casesTail`: a located `cases` followed by `clightTail` is a located `cases`
  followed by nothing, in the region whose continuation starts with `clightTail`;
* `RecursiveBasicBlockSimulation.casesTail`: a simulation of a `cases` followed by nothing, under
  the continuation that starts with `clightTail`, is one of the `cases` followed by `clightTail`.

`LocatedRecursiveWith.scalarSwitchJoinsSelected` is the recursion step from them, the counterpart
of `LocatedRecursiveWith.scalarIfJoinsSelected` (`Cases/IfJoins.lean`): at every root frame,
invariant, result relation, Clight tail, lexical root and list of entry premises, with arms that
run followed by the join points that their lowering declares and that may use the byte that selects
them.
-/

@[expose] public section

namespace CertiLean.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation

open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

/-- A recursive simulation of a `cases` followed by nothing, under the continuation that runs the
Clight statements `clightTail` first, is one of the `cases` followed by `clightTail`: the `cases`
lowers to one statement that is no `skip` (`parent`). -/
theorem casesTail
    {rt : RuntimeModel}
    {model : ClightSemantics.Model}
    {resultRelation : ExecResult rt → ClightSemantics.State model → Prop}
    {directContext : Direct.Context}
    {clightContext : ToClight.Context}
    {loweringState : ToClight.State}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {function : Clight.Function}
    {continuation : ClightSemantics.Continuation model}
    {targetLocals : ClightSemantics.LocalEnvironment model}
    {targetTemps : ClightSemantics.TempEnvironment model}
    {targetMemory : model.Memory}
    {sourceJoins : JoinEnv}
    {sourceState : rt.State}
    {caseInfo : Cases .impure}
    {sourceResult : ExecResult rt}
    {clightTail : List Clight.Statement}
    (parent : CasesLowering directContext clightContext loweringState caseInfo)
    (recursive :
      RecursiveBasicBlockSimulation resultRelation directContext clightContext loweringState
        functionEntry function
        (ClightSemantics.Continuation.afterSourceSeq clightTail continuation) targetLocals
        targetTemps targetMemory sourceJoins sourceState (.cases caseInfo) sourceResult []) :
    Nonempty
      (RecursiveBasicBlockSimulation resultRelation directContext clightContext loweringState
        functionEntry function continuation targetLocals targetTemps targetMemory sourceJoins
        sourceState (.cases caseInfo) sourceResult clightTail) := by
  obtain ⟨simulation, derivation⟩ := recursive
  cases derivation with
  | cases body =>
      exact ⟨⟨BasicBlockSimulation.withSingletonTail simulation
        (parent.simulationStatements simulation) parent.statement_ne_skip, .cases body _⟩⟩
  | successor _ shape => nomatch shape

end CertiLean.EmitC.RecursiveSimulation.RecursiveBasicBlockSimulation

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

variable
  {program : CheckedProgram}
  {runtime : Runtime.Interface}
  {primitives : Runtime.Primitives}
  {projectionIds : ProjectionHeaderClight.Identifiers}
  {directContext : Direct.Context}

/-- A located `cases` followed by the Clight statements `clightTail` is a located `cases` followed
by nothing, with `clightTail` in the continuation of its region: the `cases` is one statement of
the generated function, and it declares no join points of its own. -/
theorem LocatedEntryRelation.casesTail
    {function : Clight.Function}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel program runtime)}
    {allocation : BlockAllocation}
    {targetMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceState : Runtime.State}
    {caseInfo : Cases .impure}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    (located :
      LocatedEntryRelation program runtime projectionIds directContext function
        functionStringTable functionContinuation loweringState targetLocals targetTemps allocation
        targetMemory sourceJoins sourceState (.cases caseInfo) clightTail root) :
    LocatedEntryRelation program runtime projectionIds directContext function functionStringTable
      functionContinuation loweringState targetLocals targetTemps allocation targetMemory
      sourceJoins sourceState (.cases caseInfo) [] root := by
  obtain ⟨entry, ⟨⟨regionContinuation, region⟩⟩⟩ := located
  obtain ⟨parent⟩ := CasesLowering.ofChecked entry.checkedLowering
  have statements := (region.casesLoweringAlignment parent).1
  have occurrence := region.occurrence
  rw [statements] at occurrence
  have joins : region.joinLowering.clightStatements = [] := by
    have lowering := region.joinLowering.lowering
    rw [Except.ok.inj (region.joinLowering.emission.symm.trans
      (by simp only [Direct.emitJoinPoints]; rfl)), ToClight.lowerStatements] at lowering
    exact (congrArg Prod.fst (Except.ok.inj
      (show Except.ok ([], region.joinInitialState) = _ from lowering))).symm
  exact
    ⟨entry, ⟨⟨ClightSemantics.Continuation.afterSourceSeq clightTail regionContinuation,
      { region with
        occurrence := by
          rw [statements, List.append_nil, Clight.Statement.sourceSeq_singleton]
          exact occurrence.nest (StatementSubregion.sourceSeqStatement [] clightTail
            parent.clightStatement regionContinuation nofun)
        joinOccurrence := by
          rw [joins]
          exact ⟨⟨fun lookup => nomatch lookup⟩⟩ }⟩⟩⟩

namespace LocatedRecursiveWith

/--
**A `switch` on a byte with arms that declare join points, each arm at the fact of its selection.**
A `cases` on a `uint8_t` local (`uint8`) whose alternatives the emitter lowers to a C `switch`
(`route`), followed by the Clight statements `clightTail`, has the recursive simulation property
`LocatedRecursiveWith` when every arm has it followed by the join points of each of its lowerings
(`armTail`), at the same frame, result relation, lexical root and entry premises, under every
execution continuation with the call continuation of `executionContinuation`, and at the invariant
`armInvariant alt`. That invariant holds at every source state of `invariant`
whose discriminant reads a byte that selects the code of the arm (`selected`). The dispatch keeps
the world, the source state and the target memory. It is the case `switch` of
`scalarIfJoinsSelected`.
-/
theorem scalarSwitchJoinsSelected
    {frame : Option RootFrame}
    {invariant : Option (Runtime.State → Prop)}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
    {typeName : Name}
    {resultType discriminantType : Expr}
    {discriminant : FVarId}
    {alternatives : List (Alt .impure)}
    {clightTail : List Clight.Statement}
    {root : Option LexicalRoot}
    {premises : List (BlockAllocation → Runtime.State → Memory.State → Prop)}
    {armInvariant : Alt .impure → Option (Runtime.State → Prop)}
    (lookup : directContext.localType discriminant = some discriminantType)
    (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
    (route : caseAlternativesUseSwitch alternatives = true)
    (selected :
      ∀ alt ∈ alternatives, ∀ ⦃state : Runtime.State⦄ ⦃byte : UInt8⦄,
        InvariantHolds invariant state →
          state.read discriminant = some (.scalar (.uint8 byte)) →
            selectAlt? byte.toNat alternatives = some alt.getCode →
              InvariantHolds (armInvariant alt) state)
    (armsRecursive :
      ∀ alt ∈ alternatives, ∀ (armTail : List Clight.Statement)
          (armContinuation : ClightSemantics.Continuation (clightModel program runtime)),
        armContinuation.callContinuation = executionContinuation.callContinuation →
        (∃ (surfaceJoins : List Surface.Statement) (initialState finalState : ToClight.State),
          Direct.emitJoinPoints directContext alt.getCode = .ok surfaceJoins ∧
            (ToClight.lowerStatements LP64ClightContext.context surfaceJoins).run initialState =
              .ok (armTail, finalState)) →
        LocatedRecursiveWith frame (armInvariant alt) program runtime primitives projectionIds
          directContext lowered functionContinuation armContinuation targetLocals rootAllocation
          sourceJoins sourceResult resultRelation alt.getCode armTail root
          (entryPremises := premises)) :
    LocatedRecursiveWith frame invariant program runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation sourceJoins
      sourceResult resultRelation (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
      clightTail root (entryPremises := premises) :=
  introWith fun rootPremises located held sourceTyped holds rootExtension preserved execution => by
    obtain ⟨parent⟩ := CasesLowering.ofChecked located.entry.checkedLowering
    obtain ⟨recursive⟩ :=
      LocatedEntryRelation.scalarSwitchSimulationSelected
        (resultRelation := PinnedResultRelation resultRelation sourceResult)
        (functionEntry := Clight1FunctionEntry program runtime)
        (executionContinuation :=
          ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
        located.casesTail route lookup uint8 sourceTyped execution
        (by
          intro armState armContinuation armTail byte armCode read selection armJoins armLocated
            armExecution same
          obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
          exact
            ((armsRecursive alternative member armTail armContinuation
              (same.trans (ClightSemantics.Continuation.callContinuation_afterSourceSeq _ _))
              armJoins).elimWith rootPremises armLocated held sourceTyped
              (selected alternative member holds read selection) rootExtension preserved
              armExecution))
    exact recursive.casesTail parent

end LocatedRecursiveWith

end CertiLean.CompCert.V318.Concrete.Runtime
