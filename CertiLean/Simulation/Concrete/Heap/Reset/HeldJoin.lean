/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Reset.HeldStepsWith

/-!
# The covered reset block with releases before its reuse switch

In a `resetjp` join point `jp resetjp t f := (lets; let y := g m; dec m; jp reusejp z := body;
cases f ...)`, the code between the constructor and literal `let`s and the reuse switch holds
call `let`s, boxed scalar `let`s and releases of owned locals, in any order (`ResetHeldReady`,
Simulation/Concrete/Heap/Reset/HeldSteps.lean).

* `JumpStructuralEnvironment.countedCoveredResetHeldJoinCountedRecursive`: the counted simulation
  of such a join declaration, from the premises of
  `JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive` with `ResetHeldReady` for the
  code before the reuse switch, whose reuse body is simulated from states where the cell of `z`
  is counted.

It holds for every program, runtime, context, frame, list of locals, list of indices, set of
signatures and state.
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
open CertiLean.Simulation.Concrete.Heap

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block with call `let`s, boxed scalar `let`s and releases before its reuse
switch.** Under lexical entries anchored at `root` and before the Clight tail `clightTail`, every
join declaration `jp resetjp t f := (lets; code)` (`value`, `params`) whose continuation `next` is
a switch that `resetSwitchOf?` reads (`sw`, with the origin `x`, the projections `released` and
the incremented locals `masked`) has a counted simulation from the headroom
`headroom + cost + masked.length` at the fact `CoveredFact frame (x :: owned)`,
`ResetPositions x released masked indices` and `ObjectLocalsBoxed directContext (masked ++ owned)`,
for every program, runtime, set of signatures, pair of primitives `primitives` and `base`, frame,
list of owned locals and list of field indices, under the premises of
`JumpStructuralEnvironment.countedCoveredResetCallsJoinRecursive`, except that the code `code`
after the constructor and literal `let`s `lets` is any code of `ResetHeldReady` (`steps`) before
the reuse switch `jp reusejp z := body; cases f ...`, from the owned locals `masked' ++ owned'` to
`held` at the summed callee cost `cost`, with the locals of `lets` counted at its start: call
`let`s, boxed scalar `let`s and releases `dec m` of owned locals, in any order, each binding no
name of `t`, `f` or of a local of `masked'`; and the
literal refinement of `primitives` at the 64-bit limits (`literalRefinement`) is a premise. It is
`countedCoveredResetEntryRecursive` from the headroom `headroom + cost`, whose body is the
constructor `let`s (`LocatedEntryRelation.countedResetLetsCountedRecursive`), then `code`
(`LocatedEntryRelation.countedResetHeldCountedRecursive` at `ResetReuseEntryHeld` of
`masked' ++ owned'`),
then the reuse block at `held` (`LocatedEntryRelation.countedHeldReuseJoinCountedRecursive`).
The body of `reusejp` has a simulation at `CoveredFact frame (z :: restOwned)` and
`State.CountedAt z` (`reuseBodyRecursive`): the cell that `z` names is counted at every jump to
`reusejp`.
-/
theorem JumpStructuralEnvironment.countedCoveredResetHeldJoinCountedRecursive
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
    {primitives base : Runtime.Primitives}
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
    {headroom cost : Nat} {code : Code .impure}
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
    (constructorIncludes :
      ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection base signatures)
    (images :
      ∀ ⦃name : Name⦄ ⦃values : List CertiLean.Runtime.Value⦄
        ⦃state finalState : CertiLean.Runtime.State⦄ ⦃result : CertiLean.Runtime.Value⦄,
        primitives.call name values state finalState result →
          CertiLean.Runtime.CallImages base.call 3 name values state finalState result)
    (around :
      CertiLean.Runtime.CallContractAround (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {masked' owned' held : List FVarId}
    {indices' : List Nat}
    (switch : Source.Ownership.resetSwitchOf? fuel decl next = some sw)
    (value : decl.value = lets.foldr (fun declaration code => .let declaration code) code)
    (chain :
      ResetLets directContext token.fvarId flag.fvarId lets sw.masked indices owned masked'
        indices' owned')
    (literals : ResetLiterals primitives runtimeHeader lets)
    (steps :
      ResetHeldReady certified program runtime primitives directContext lowered.function signatures
        token.fvarId flag.fvarId masked'
        (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
        (lets.map (·.fvarId)) (masked' ++ owned') code held cost)
    (literalRefinement :
      CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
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
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + (headroom + cost) < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : held.Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ masked'.zip indices')
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (reuseBodyRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context reuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              ((sourceJoins.insert decl).insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState ∧
                    sourceState.CountedAt z.fvarId])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + cost + sw.masked.length)
      (fun source => CoveredFact frame (sw.origin :: owned) source ∧
        (∀ cell, source.read sw.origin = some (.heap cell) →
          ResetPositions sw.origin sw.released sw.masked indices source) ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source)
      (.jp decl next) root clightTail :=
  JumpStructuralEnvironment.countedCoveredResetEntryRecursive projection_eq certificate
    composites_eq includes decrementRefinement checkedProgramInput directTarget exclusive
    objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
    argumentsEnvironment header structural switch params typed declarationType discriminantType
    releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct (by
      rw [value]
      intro bodyContinuation callContinuation_eq surfaceBody bodyInitialState bodyFinalState
        clightBodies bodyLowering
      refine LocatedEntryRelation.countedResetLetsCountedRecursive constructorIncludes
        checkedProgramInput argumentsEnvironment.directContext_eq functionNames objectSetHeader
        room chain literals ?_
      rw [show ResetReuseEntry directContext frame owned' masked' indices' sw.size token.fvarId
          flag.fvarId = ResetReuseEntryHeld directContext frame (masked' ++ owned') masked'
            indices' sw.size token.fvarId flag.fvarId from
        funext fun _ => rfl]
      exact LocatedEntryRelation.countedResetHeldCountedRecursive (indices := indices')
        (size := sw.size) runs images around argumentsEnvironment header literalRefinement
        includes decrementRefinement checkedProgramInput decrementHeader functionNames projection_eq
        incrementHeader directTarget certificate composites_eq compatibility setterIncludes setters
        littleEndian constructorIncludes objectSetHeader steps room
        (LocatedEntryRelation.countedHeldReuseJoinCountedRecursive constructorIncludes setterIncludes
          argumentsEnvironment objectSetHeader tagHeader setters littleEndian compatibility header
          structural reuseSwitch reuseTarget reuseParams flagType reference
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right headroom cost) 1) room)
          fits consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
          fastReorder zFresh (fun same => reuseBodyRecursive (same.trans callContinuation_eq))))

end CertiLean.CompCert.V318.Concrete.Runtime
