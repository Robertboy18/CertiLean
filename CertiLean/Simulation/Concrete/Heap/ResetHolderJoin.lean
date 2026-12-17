/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ResetHeldJoin
import CertiLean.Simulation.Concrete.Heap.ResetHeldNested

/-!
# The covered reset block whose body resets one of its field locals

Lean's expansion of a nested field update `{ s with a := { s.a with b := v } }` resets the outer
object `x` and, in the body of its `resetjp`, the field local `h := proj[i] x` read before it:

```
let h := proj[i] x; ...
jp resetjp t f :=
  let y₁ := proj[j₁] h; ...            -- the field reads of the holder `h`
  jp resetjp' t' f' :=
    jp reusejp' z' :=
      jp reusejp z := body; cases f ... -- the outer reuse switch
    cases f' ...                        -- the inner reuse switch, from the reads and `t'`
  isShared h ...                        -- the inner reset switch
isShared x ...                          -- the outer reset switch
```

* `JumpStructuralEnvironment.countedCoveredResetHolderJoinRecursive`: the counted simulation of
  such a join declaration at the covered fact, from the premises of the outer block
  (`countedCoveredResetEntryCellsRecursive`,
  `LocatedEntryRelation.countedHeldReuseJoinCountedRecursive`)
  and of the inner block (`JumpStructuralEnvironment.countedHeldNestedResetRecursive`), when every
  object that `h` reads at the entry has `count` object fields (`HolderFields`), which the steps of
  the outer reset switch keep.
* `JumpStructuralEnvironment.countedCoveredResetHolderLiteralsJoinWith`: the same under one
  further entry premise kept by the steps of the outer block, with the field reads of the holder
  given by any simulation step under that premise, as the scalar field reads of `HolderScalarReads`
  are, with `let`s of unboxed scalar literals, boxed scalars and constructors in the inner block
  before its reuse switch, and with
  the simulation of the inner reuse body at the entry fact of the outer reuse switch as a premise,
  so that this body may run further steps (`ResetHeldReady`) before the outer reuse switch; the
  theorem above is its instance at the premise `True`, no `let` and no such step.

It holds for every program, runtime, context, frame, list of locals, list of indices and state.
-/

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
**The covered reset block whose body resets a field local, after `let`s in the inner
block.** `countedCoveredResetHolderJoinRecursive` under one further entry premise `extra` that
the steps of the outer reset block keep (`KeepsLetAssign`, `KeepsJump`, `KeepsIncrementZero`,
`KeepsDecrement`, `KeepsRelease`, `KeepsPreserveTarget`; `ScalarHeapReady` meets them all), with
the field reads `lets` of the holder `h` given by any simulation step `readsRecursive` that extends
a simulation of the inner reset block from the field positions of `h` to one of `lets` followed by
it from `HolderFields h count`, both under `extra` and the entry fact of the outer reuse switch,
for an inner reset block whose body runs the `let`s `innerLets` of unboxed scalar literals,
boxed scalars and constructors before its reuse switch on the owned locals `letsHeld innerLets
(masked' ++ owned')` that they leave, which pass `letsReady (reuseLetReady masked')` from
`masked' ++ owned'` (`readyLets`, by `rfl` at no `let`) and whose locals have the name of no
local of `t :: f :: masked`, of the inner token and flag, or of the inner field locals and owned
locals (`literals`), and with the simulation of
the body of the inner reuse join `reusejp'` given as a premise (`innerReuseRecursive`) in place of
the premises of the outer reuse switch: when the body of `reusejp'` has a simulation from
`headroom` at the entry fact
`ResetReuseEntryHeldCells directContext frame (z' :: restOwned') masked indices size t f []` of the
outer reuse switch, with `z'` counted, under the join environment that contains the three join
declarations, for every continuation with the call continuation of `executionContinuation` and
every emitted lowering of that body, the join declaration has a counted simulation under
`CountsReady` from `headroom + masked'.length + masked.length`, the fact of
`countedCoveredResetHolderJoinRecursive` and `extra`, for every frame, lists of owned locals, lists
of field indices, count and `extra`. The body of `reusejp'` may run any steps before the outer
reuse switch that keep that entry fact.

It is `countedCoveredResetEntryCellsErasedExtra` at no open cell, keeping `HolderFields h count`,
whose body is `readsRecursive` of the inner block
(`JumpStructuralEnvironment.countedCoveredResetNestedLiteralsReuseRecursive`, entered by
`ResetReuseEntryHeldCells.nestedEntry`), whose reuse body is `innerReuseRecursive`.
-/
theorem JumpStructuralEnvironment.countedCoveredResetHolderLiteralsJoinWith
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
    (room : 1 + headroom < 2 ^ 31)
    {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
    {innerSw : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
    {innerOwned : List FVarId} {innerIndices : List Nat}
    {innerReuseJoin : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
    {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
    {innerReuseFuel : Nat} {innerZ : Param .impure}
    {innerConsumed innerRestOwned : List FVarId} {innerPairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {count : Nat}
    (value : decl.value = lets.foldr (fun declaration code => .let declaration code)
      (.jp innerDecl innerNext))
    (holderReorder : (sw.masked ++ owned).Perm (innerSw.origin :: innerOwned))
    (innerSwitch : Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some innerSw)
    (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
    (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
    (innerDeclarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
    (innerDiscriminantType : directContext.localType innerSw.check = some ImpureType.uint8)
    (innerReleasedFresh : ∀ pair ∈ innerSw.released, innerSw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned, other.name ≠ pair.1.name)
    (innerCheckReleased : ∀ pair ∈ innerSw.released, pair.1.name ≠ innerSw.check.name)
    (innerCheckFresh : ∀ other ∈ innerSw.masked ++ innerOwned, other.name ≠ innerSw.check.name)
    (innerTokenFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerToken.fvarId.name)
    (innerFlagFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerFlag.fvarId.name)
    (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
    (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerSw.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
        other.name ≠ innerFlag.fvarId.name ∧ ∀ pair ∈ innerSw.released, other.name ≠ pair.1.name)
    {innerLets : List (LetDecl .impure)}
    (innerValue :
      innerDecl.value = innerLets.foldr (fun declaration code => .let declaration code)
        (.jp innerReuseJoin
          (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩))))
    (literalRefinement :
      innerLets ≠ [] → CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (literals : ∀ declaration ∈ innerLets, ((∃ literal, declaration.value = .lit literal ∧
        LiteralLowering.IsScalarLiteral literal) ∨
        (∃ index, Clight1.BoxedScalarValue index declaration.value ∧ index < 2 ^ 31 ∧
          Direct.isObjectType declaration.type = true) ∨
        ∃ info arguments, ∃ consumed : List FVarId, declaration.value = .ctor info arguments ∧
          arguments.toList = consumed.map (fun id => (.fvar id : Arg .impure)) ∧
          ¬(info.size = 0 && info.usize = 0 && info.ssize = 0) ∧
          ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
            Direct.isObjectType type = true) ∧
      (∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
        other.name ≠ declaration.fvarId.name) ∧
      innerToken.fvarId.name ≠ declaration.fvarId.name ∧
      innerFlag.fvarId.name ≠ declaration.fvarId.name ∧
      ∀ other ∈ innerSw.masked ++ innerOwned, other.name ≠ declaration.fvarId.name)
    (innerReuseSwitch :
      Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
        some innerRsw)
    (innerReuseTarget : innerRsw.target = innerReuseJoin.fvarId)
    (innerReuseParams : innerReuseJoin.params.toList = [innerZ])
    (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
    (innerReference :
      ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
    (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
    (innerConsumedArgs : innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
    (innerConsumedTypes :
      ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (innerSlowReorder : (letsHeld innerLets (innerSw.masked ++ innerOwned)).Perm
      (innerConsumed ++ innerRestOwned))
    (innerAllocFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ innerSw.masked.zip innerIndices)
    (innerStoredPositions :
      (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm (List.range innerSw.size))
    (innerFastReorder :
      (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRestOwned)).Perm
        (letsHeld innerLets (innerSw.masked ++ innerOwned)))
    (innerZFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerZ.fvarId.name)
    (reuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ innerRestOwned, id ∈ innerOwned)
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (readsRecursive :
      ∀ {bodyContinuation : ClightSemantics.Continuation (clightModel program runtime)}
        {clightBody : List Clight.Statement},
        LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives ids.release.projection directContext lowered functionContinuation
            bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
            resultRelation (.jp innerDecl innerNext) clightBody root
            (entryPremises :=
              [CountsReady (headroom + innerSw.masked.length),
                fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                  (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId []
                  sourceState ∧
                  ResetPositions innerSw.origin innerSw.released innerSw.masked innerIndices
                    sourceState,
                extra]) →
          LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
            primitives ids.release.projection directContext lowered functionContinuation
            bodyContinuation targetLocals rootAllocation (sourceJoins.insert decl) sourceResult
            resultRelation (lets.foldr (fun declaration code => .let declaration code)
              (.jp innerDecl innerNext)) clightBody root
            (entryPremises :=
              [CountsReady (headroom + innerSw.masked.length),
                fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                  (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId []
                  sourceState ∧ HolderFields innerSw.origin count sourceState,
                extra]))
    (innerReuseRecursive :
      ∀ {bodyContinuation :
          ClightSemantics.Continuation (clightModel program runtime)},
        bodyContinuation.callContinuation = executionContinuation.callContinuation →
          ∀ {surfaceBody : Surface.Statement}
            {bodyInitialState bodyFinalState : ToClight.State}
            {clightBodies : List Clight.Statement}
            (bodyLowering :
              SingletonEmittedCodeLowering directContext
                LP64ClightContext.context innerReuseJoin.value surfaceBody
                bodyInitialState bodyFinalState clightBodies),
            LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime
              primitives ids.release.projection directContext lowered functionContinuation
              bodyContinuation targetLocals rootAllocation
              (((sourceJoins.insert decl).insert innerDecl).insert innerReuseJoin)
              sourceResult resultRelation innerReuseJoin.value bodyLowering.lowering.clightJoins
              root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => ResetReuseEntryHeldCells directContext frame
                    (innerZ.fvarId :: innerRestOwned) sw.masked indices sw.size token.fvarId
                    flag.fvarId [] sourceState ∧ sourceState.CountedAt innerZ.fvarId]))
    (readyLets :
      letsReady (reuseLetReady innerSw.masked) innerLets (innerSw.masked ++ innerOwned) = true :=
        by rfl) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult resultRelation (.jp decl next)
      clightTail root
      (entryPremises :=
        [CountsReady (headroom + innerSw.masked.length + sw.masked.length),
          fun _ source _ => (CoveredFact frame (sw.origin :: owned) source ∧
            ResetPositions sw.origin sw.released sw.masked indices source ∧
            ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧
            HolderFields innerSw.origin count source,
          extra]) := by
  have holderMember : innerSw.origin ∈ sw.masked ++ owned :=
    holderReorder.symm.subset List.mem_cons_self
  have holderWide : innerSw.origin ∈ sw.masked ++ sw.origin :: owned := by
    rcases List.mem_append.mp holderMember with member | member
    · exact List.mem_append_left _ member
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ member)
  have general := JumpStructuralEnvironment.countedCoveredResetEntryCellsErasedExtra (cells := [])
    (clightTail := clightTail) (headroom := headroom + innerSw.masked.length)
    projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural switch params typed declarationType
    discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
    (fun _ member => absurd member List.not_mem_nil)
    (keep := HolderFields innerSw.origin count) (guarded := [innerSw.origin])
    (fun other member => by
      obtain rfl := List.mem_singleton.mp member
      exact ⟨checkFresh _ holderMember, tokenFresh _ holderWide, flagFresh _ holderWide,
        fun pair released => (releasedFresh pair released).2 _ holderWide⟩)
    (fun holds fresh => holds.write (fresh _ List.mem_cons_self))
    (fun holds erasure _ => holds.of_countErasure erasure)
    extraLetAssign extraJump extraIncrement extraDecrement extraRelease extraPreserve
    (by
      rw [value]
      intro bodyContinuation callContinuation_eq _ _ _ _ bodyLowering
      have nested := countedCoveredResetNestedLiteralsReuseRecursive
        (executionContinuation := bodyContinuation) (sourceJoins := sourceJoins.insert decl)
        (clightTail := bodyLowering.lowering.clightJoins) (cells := []) (frame := frame)
        (outerIndices := indices) (outerSize := sw.size)
        projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
        directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader
        functionNames compatibility argumentsEnvironment header structural innerSwitch
        innerParams innerTyped innerDeclarationType innerDiscriminantType innerReleasedFresh
        innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh innerDistinct
        (fun _ member => absurd member List.not_mem_nil) outerFresh constructorIncludes
        setterIncludes objectSetHeader tagHeader setters littleEndian innerValue literalRefinement
        literals
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference room
        innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh
        innerKeptPairs innerStoredPositions innerFastReorder innerZFresh reuseFresh
        ownedAllocFresh restKept
        (fun reuseCall_eq => innerReuseRecursive (reuseCall_eq.trans callContinuation_eq))
        readyLets
      have reads := readsRecursive (bodyContinuation := bodyContinuation)
        (clightBody := bodyLowering.lowering.clightJoins) (by
          intro valid avoids below unreserved _ _ _ _ _ located counts holds _ typedState
          exact nested valid avoids below unreserved located counts
            (holds.1.nestedEntry (fun _ member => absurd member List.not_mem_nil)
              typedState.objectLocalsBoxed holds.2 holderReorder)
            typedState)
      intro valid avoids below unreserved _ _ _ _ _ located counts holds held
      exact reads valid avoids below unreserved located counts ⟨holds.1, holds.2.1⟩ held)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds held
  exact general valid avoids below unreserved located counts
    ⟨⟨ResetCellsFact.nil_iff.mpr holds.1.1, fun _ _ => holds.1.2.1, holds.1.2.2⟩, holds.2⟩ held

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**The covered reset block whose body resets a field local.** Under lexical entries anchored at
`root` and before the Clight tail `clightTail`, every join declaration `jp resetjp t f := body`
(`decl`, `params`) whose continuation `next` is a switch that `resetSwitchOf?` reads (`sw`, with the
origin `x`, the projections `released` and the field locals `masked`), and whose body is the field
reads `lets` of an owned local `h` (`reads`, `nonempty`, `positions`, `readsFresh`) followed by
the reset block `jp resetjp' t' f' := (jp reusejp' z' := inner; cases f' ...); next'` of `h`
(`innerSwitch`, `innerValue`, with `h :: owned'` the owned locals `masked ++ owned` up to order,
`holderReorder`), whose reuse body `inner` is the outer reuse switch
`jp reusejp z := reuseBody; cases f ...` (`innerReuseValue`), has a counted simulation from
`headroom + masked'.length + masked.length` at the fact `CoveredFact frame (x :: owned)`,
`ResetPositions x released masked indices`, `ObjectLocalsBoxed directContext (masked ++ owned)` and
`HolderFields h count`, for every frame, lists of owned locals, lists of field indices and count,
when the premises of the outer reset and reuse switches hold as in
`JumpStructuralEnvironment.countedCoveredResetHeldJoinCountedRecursive` (with the owned locals
`z' :: restOwned'` at the outer reuse switch), the premises of the inner block hold as in
`JumpStructuralEnvironment.countedHeldNestedResetRecursive`, and `reuseBody` has a simulation at
`CoveredFact frame (z :: restOwned)` from `headroom` under the join environment that contains the
four declarations (`reuseBodyRecursive`).

It is `countedCoveredResetHolderLiteralsJoinWith` at the further premise `True` and no inner
`let`, whose reads are `LocatedEntryRelation.countedHolderFieldsReadsRecursive` at the entry fact of
the outer reuse switch (`ResetReuseEntryHeldCells.writeFresh` for the write of each read local) and
whose inner reuse body is the outer reuse switch,
`LocatedEntryRelation.countedHeldReuseJoinCountedRecursive`.
-/
theorem JumpStructuralEnvironment.countedCoveredResetHolderJoinRecursive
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
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {clightTail : List Clight.Statement}
    {token flag : Param .impure}
    {frame : List CertiLean.Runtime.Value} {owned : List FVarId} {indices : List Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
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
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
    {innerSw : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
    {innerOwned : List FVarId} {innerIndices : List Nat}
    {innerReuseJoin : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
    {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
    {innerReuseFuel : Nat} {innerZ : Param .impure}
    {innerConsumed innerRestOwned : List FVarId} {innerPairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {holderPairs : List (FVarId × Nat)} {count : Nat}
    (slowReorder : (innerZ.fvarId :: innerRestOwned).Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (innerZ.fvarId :: innerRestOwned))
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (value : decl.value = lets.foldr (fun declaration code => .let declaration code)
      (.jp innerDecl innerNext))
    (reads : HolderReads innerSw.origin lets holderPairs [] [] innerSw.released innerSw.masked
      innerIndices)
    (nonempty : lets ≠ [])
    (positions : (holderPairs.map Prod.snd).Perm (List.range count))
    (readsFresh : ∀ declaration ∈ lets,
      ∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ owned),
        other.name ≠ declaration.fvarId.name)
    (holderReorder : (sw.masked ++ owned).Perm (innerSw.origin :: innerOwned))
    (innerSwitch : Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some innerSw)
    (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
    (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
    (innerDeclarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
    (innerDiscriminantType : directContext.localType innerSw.check = some ImpureType.uint8)
    (innerReleasedFresh : ∀ pair ∈ innerSw.released, innerSw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned, other.name ≠ pair.1.name)
    (innerCheckReleased : ∀ pair ∈ innerSw.released, pair.1.name ≠ innerSw.check.name)
    (innerCheckFresh : ∀ other ∈ innerSw.masked ++ innerOwned, other.name ≠ innerSw.check.name)
    (innerTokenFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerToken.fvarId.name)
    (innerFlagFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerFlag.fvarId.name)
    (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
    (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerSw.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
        other.name ≠ innerFlag.fvarId.name ∧ ∀ pair ∈ innerSw.released, other.name ≠ pair.1.name)
    (innerValue :
      innerDecl.value = .jp innerReuseJoin
        (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)))
    (innerReuseSwitch :
      Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
        some innerRsw)
    (innerReuseTarget : innerRsw.target = innerReuseJoin.fvarId)
    (innerReuseParams : innerReuseJoin.params.toList = [innerZ])
    (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
    (innerReference :
      ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
    (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
    (innerConsumedArgs : innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
    (innerConsumedTypes :
      ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (innerSlowReorder : (innerSw.masked ++ innerOwned).Perm (innerConsumed ++ innerRestOwned))
    (innerAllocFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ innerSw.masked.zip innerIndices)
    (innerStoredPositions :
      (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm (List.range innerSw.size))
    (innerFastReorder :
      (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRestOwned)).Perm
        (innerSw.masked ++ innerOwned))
    (innerZFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerZ.fvarId.name)
    (reuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ innerRestOwned, id ∈ innerOwned)
    (innerReuseValue :
      innerReuseJoin.value = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId
        ⟨alternatives⟩)))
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
              ((((sourceJoins.insert decl).insert innerDecl).insert innerReuseJoin).insert
                reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + innerSw.masked.length + sw.masked.length)
      (fun source => (CoveredFact frame (sw.origin :: owned) source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source) ∧
        HolderFields innerSw.origin count source)
      (.jp decl next) root clightTail :=
  LocatedRecursiveWith.withTrue_iff.mp
    (countedCoveredResetHolderLiteralsJoinWith (extra := fun _ _ _ => True) (innerLets := [])
      projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
      directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
      compatibility argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader
      tagHeader setters littleEndian structural switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct room
      value holderReorder innerSwitch innerParams innerTyped innerDeclarationType
      innerDiscriminantType innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh
      innerFlagFresh innerDistinct outerFresh innerValue (fun empty => absurd rfl empty)
      (fun _ member => absurd member List.not_mem_nil) innerReuseSwitch innerReuseTarget
      innerReuseParams innerFlagType innerReference innerFits innerConsumedArgs innerConsumedTypes
      innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder
      innerZFresh reuseFresh ownedAllocFresh restKept (by unfold KeepsLetAssign; intros; trivial)
      (by unfold KeepsJump; intros; trivial) (by unfold KeepsIncrementZero; intros; trivial)
      (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
      (by unfold KeepsPreserveTarget; intros; trivial)
      (fun {_} {_} next => by
        rw [projection_eq] at next ⊢
        exact LocatedRecursiveWith.withTrue_iff.mpr
          (LocatedEntryRelation.countedHolderFieldsReadsRecursive reads nonempty positions
            certificate composites_eq functionNames compatibility
            (fun declaration member {_} {_} holds => holds.writeFresh
              (fun other inside => readsFresh declaration member other
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)))
              (fun other inside => readsFresh declaration member other
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ inside))))
              (readsFresh declaration member _ List.mem_cons_self)
              (readsFresh declaration member _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            (LocatedRecursiveWith.withTrue_iff.mp next)))
      (by
        rw [innerReuseValue]
        intro reuseContinuation reuseCall_eq _ _ _ _ reuseLowering valid avoids below unreserved
          _ _ _ _ _ located counts holds
        exact LocatedEntryRelation.countedHeldReuseJoinCountedRecursive (frame := frame)
          (masked := sw.masked) (indices := indices) (size := sw.size)
          constructorIncludes setterIncludes argumentsEnvironment objectSetHeader tagHeader
          setters littleEndian compatibility header structural reuseSwitch reuseTarget
          reuseParams flagType reference room fits consumedArgs consumedTypes slowReorder
          allocFresh keptPairs storedPositions fastReorder zFresh
          (fun same => by
            intro _ _ _ _ bodyLowering valid avoids below unreserved _ _ _ _ _ located counts
              holds
            exact reuseBodyRecursive (same.trans reuseCall_eq)
              bodyLowering valid avoids below unreserved located counts holds.1)
          valid avoids below unreserved located counts holds.1))

end CertiLean.CompCert.V318.Concrete.Runtime
