/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Reset.Nested

/-!
# A reset block on a field local of an enclosing reset block, then the enclosing reuse switch

Lean's reset and reuse expansion of a field update of a field, such as
`{ o with i := { o.i with a := x } }`, gives

```
jp resetjp t f :=                      -- the outer block, of the reset local o
  let b := i.j;                        -- a field read of the field local i of o
  jp resetjp' t' f' :=                 -- the inner block, of the reset local i
    jp reusejp' z' :=                  -- its reuse body is the outer reuse switch
      jp reusejp z := body;
      cases f ...
    cases f' ...
  next'
next
```

* `JumpStructuralEnvironment.countedCoveredResetNestedJoinRecursive`: the counted simulation of
  such an outer join declaration, from the covered fact of the outer block with the constructor
  shapes `ResetFieldsShaped` of its field locals, when `body` has one at the covered fact of the
  locals the outer reuse switch leaves.

It holds for every program, runtime, context, frame, lists of locals, indices and shapes, set of
layouts and state. The outer body here is one field read before the inner block; constructor
`let`s, call `let`s and releases between them are not covered.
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
open CertiLean.Simulation.Concrete.Heap (ConstructorLayout)

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**A reset block on a field local of an enclosing reset block, whose reuse body is the enclosing
reuse switch.** Under lexical entries anchored at `root` and before the Clight tail `clightTail`,
every join declaration `jp resetjp t f := (let b := i.j; jp resetjp' t' f' := (jp reusejp' z' :=
(jp reusejp z := body; cases f ...); cases f' ...); next'); next` (`decl`, `value`, `innerValue`,
`innerReuseValue`) whose continuation `next` is a switch that `resetSwitchOf?` reads (`sw`, with
the origin `o`), and whose inner block `resetjp'` is a switch that `resetSwitchOf?` reads
(`inner`, with the origin `i` and the one masked local `b`), has a counted simulation from the
headroom `headroom + inner.masked.length + sw.masked.length` at the fact
`CoveredFact frame (o :: owned)`, `ResetPositions o released masked indices`,
`ObjectLocalsBoxed directContext (masked ++ owned)`, `ResetFieldsShaped shapes` and
`ObjectLocalsBoxed directContext boxedLocals`, for every program, runtime, set of signatures,
frame, lists of owned locals, field indices, shapes and boxed locals, when: the premises of
`countedCoveredResetEntryCellsRecursive` hold for the outer block at no open cell, with the
guarded locals `shapes.map Prod.fst ++ boxedLocals` (`guardedFresh`); `i` has the layouts
`layouts` in `shapes` (`member`), each with `count` object fields (`sized`), whose positions are
`j` and the released positions of the inner block (`positions`); the owned locals of the outer
body are a reordering of `i :: innerOwned` (`reorder`), each of `innerOwned` in `boxedLocals`
(`sub`); `b` has none of the names of the outer owned locals, token and flag (`readFresh`,
`readTokenFresh`, `readFlagFresh`); the premises of
`countedCoveredResetNestedLiteralsReuseRecursive` at no `let` hold for the inner block at the
owned locals `innerOwned`, the indices `[j]` and the enclosing masked locals, indices, size, token
and flag of the outer block; the premises of
`LocatedEntryRelation.countedHeldReuseJoinCountedRecursive` hold for the outer reuse switch at the owned
locals `z' :: innerRest` that the inner reuse switch leaves; and `body` has a simulation at
`CoveredFact frame (z :: restOwned)` from `headroom` under the join environment that contains the
four join points (`reuseBodyRecursive`). It is `countedCoveredResetEntryCellsRecursive` at the
kept fact `ResetFieldsShaped shapes ∧ ObjectLocalsBoxed directContext boxedLocals`
(`ResetFieldsShaped.keep_boxed`), whose body is the field read
(`LocatedEntryRelation.countedProjectionLetRecursive`, with the transport
`ResetReuseEntryHeldCells.write_first_kept`), then the inner block
(`countedCoveredResetNestedLiteralsReuseRecursive` at no `let`), whose reuse body is the outer
reuse switch (`LocatedEntryRelation.countedHeldReuseJoinCountedRecursive`).
-/
theorem JumpStructuralEnvironment.countedCoveredResetNestedJoinRecursive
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
    {clightTail : List Clight.Statement} {frame : List CertiLean.Runtime.Value}
    {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
    {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
    {owned : List FVarId} {indices : List Nat}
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
    {shapes : List (FVarId × List ConstructorLayout)} {boxedLocals : List FVarId}
    (guardedFresh : ∀ other ∈ shapes.map Prod.fst ++ boxedLocals, other.name ≠ sw.check.name ∧
      other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
      ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
    {read : LetDecl .impure} {index count : Nat} {layouts : List ConstructorLayout}
    {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
    {inner : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
    {innerOwned : List FVarId}
    (value : decl.value = .let read (.jp innerDecl innerNext))
    (readValue : read.value = .oproj index inner.origin)
    (readType : Direct.isObjectType read.type = true)
    (member : (inner.origin, layouts) ∈ shapes)
    (sized : ∀ layout ∈ layouts, layout.objectFields = count)
    (positions : (index :: inner.released.map Prod.snd).Perm (List.range count))
    (reorder : (sw.masked ++ owned).Perm (inner.origin :: innerOwned))
    (sub : ∀ id ∈ innerOwned, id ∈ boxedLocals)
    (readFresh : ∀ other ∈ sw.masked ++ owned, other.name ≠ read.fvarId.name)
    (readTokenFresh : token.fvarId.name ≠ read.fvarId.name)
    (readFlagFresh : flag.fvarId.name ≠ read.fvarId.name)
    (innerSwitch : Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some inner)
    (innerMasked : inner.masked = [read.fvarId])
    (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
    (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
    (innerDeclarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
    (innerDiscriminantType : directContext.localType inner.check = some ImpureType.uint8)
    (innerReleasedFresh : ∀ pair ∈ inner.released, inner.origin.name ≠ pair.1.name ∧
      ∀ other ∈ inner.masked ++ inner.origin :: innerOwned, other.name ≠ pair.1.name)
    (innerCheckReleased : ∀ pair ∈ inner.released, pair.1.name ≠ inner.check.name)
    (innerCheckFresh : ∀ other ∈ inner.masked ++ innerOwned, other.name ≠ inner.check.name)
    (innerTokenFresh :
      ∀ other ∈ inner.masked ++ inner.origin :: innerOwned, other.name ≠ innerToken.fvarId.name)
    (innerFlagFresh :
      ∀ other ∈ inner.masked ++ inner.origin :: innerOwned, other.name ≠ innerFlag.fvarId.name)
    (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
    (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ inner.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
        other.name ≠ innerFlag.fvarId.name ∧ ∀ pair ∈ inner.released, other.name ≠ pair.1.name)
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    {innerReuse : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
    {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
    {innerReuseFuel : Nat} {innerZ : Param .impure} {innerConsumed innerRest : List FVarId}
    {innerPairs : List (FVarId × Nat)}
    (innerValue :
      innerDecl.value = .jp innerReuse
        (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)))
    (innerReuseSwitch :
      Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
        some innerRsw)
    (innerReuseTarget : innerRsw.target = innerReuse.fvarId)
    (innerReuseParams : innerReuse.params.toList = [innerZ])
    (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
    (innerReference :
      ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
    (room : 1 + headroom < 2 ^ 31)
    (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
    (innerConsumedArgs : innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
    (innerConsumedTypes :
      ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (innerSlowReorder : (inner.masked ++ innerOwned).Perm (innerConsumed ++ innerRest))
    (innerAllocFresh : ∀ other ∈ innerRest, other.name ≠ innerRsw.alloc.fvarId.name)
    (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ inner.masked.zip [index])
    (innerStoredPositions :
      (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm (List.range inner.size))
    (innerFastReorder :
      (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRest)).Perm
        (inner.masked ++ innerOwned))
    (innerZFresh : ∀ other ∈ innerRest, other.name ≠ innerZ.fvarId.name)
    (innerReuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
    (innerOwnedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (innerRestKept : ∀ id ∈ innerRest, id ∈ innerOwned)
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    (innerReuseValue :
      innerReuse.value =
        .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
    (reuseSwitch : Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : (innerZ.fvarId :: innerRest).Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (innerZ.fvarId :: innerRest))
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
              ((((sourceJoins.insert decl).insert innerDecl).insert innerReuse).insert reuseJoin)
              sourceResult resultRelation reuseJoin.value bodyLowering.lowering.clightJoins root
              (entryPremises :=
                [CountsReady headroom,
                  fun _ sourceState _ => CoveredFact frame (z.fvarId :: restOwned) sourceState])) :
    CountedLocatedRecursiveWith program runtime primitives ids.release.projection
      directContext lowered functionContinuation executionContinuation targetLocals
      rootAllocation reserved rootMemory sourceJoins sourceResult resultRelation
      (headroom + inner.masked.length + sw.masked.length)
      (fun source => CoveredFact frame (sw.origin :: owned) source ∧
        ResetPositions sw.origin sw.released sw.masked indices source ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) source ∧
        ResetFieldsShaped shapes source ∧ ObjectLocalsBoxed directContext boxedLocals source)
      (.jp decl next) root clightTail := by
  have block := JumpStructuralEnvironment.countedCoveredResetEntryCellsRecursive (cells := [])
    (keep := fun state => ResetFieldsShaped shapes state ∧
      ObjectLocalsBoxed directContext boxedLocals state)
    (guarded := shapes.map Prod.fst ++ boxedLocals) (headroom := headroom + inner.masked.length)
    (clightTail := clightTail) projection_eq certificate composites_eq includes
    decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
    incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
    structural switch params typed declarationType discriminantType releasedFresh checkReleased
    checkFresh tokenFresh flagFresh distinct (fun _ member => absurd member List.not_mem_nil)
    guardedFresh ResetFieldsShaped.keep_boxed.1
    (fun kept erasure _ => ResetFieldsShaped.keep_boxed.2 kept erasure) (by
      rw [value]
      intro bodyContinuation callEq surfaceBody bodyInitialState bodyFinalState clightBodies
        bodyLowering
      have innerBlock := JumpStructuralEnvironment.countedCoveredResetNestedLiteralsReuseRecursive
        (lets := []) (executionContinuation := bodyContinuation)
        (sourceJoins := sourceJoins.insert decl) (clightTail := bodyLowering.lowering.clightJoins)
        (frame := frame) (cells := []) (owned := innerOwned) (indices := [index])
        (headroom := headroom) projection_eq certificate composites_eq includes decrementRefinement
        checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
        decrementHeader functionNames compatibility argumentsEnvironment header structural
        innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
        innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
        innerDistinct (fun _ member => absurd member List.not_mem_nil) outerFresh
        constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian innerValue
        (fun empty => absurd rfl empty) (fun _ member => absurd member List.not_mem_nil)
        innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference room
        innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder innerAllocFresh
        innerKeptPairs innerStoredPositions innerFastReorder innerZFresh innerReuseFresh
        innerOwnedAllocFresh innerRestKept (by
          rw [innerReuseValue]
          intro reuseContinuation reuseCall _ _ _ _ reuseLowering valid avoids below unreserved
            _ _ _ _ _ located counts holds
          exact LocatedEntryRelation.countedHeldReuseJoinCountedRecursive
            (clightTail := reuseLowering.lowering.clightJoins) constructorIncludes setterIncludes
            argumentsEnvironment objectSetHeader tagHeader setters littleEndian compatibility
            header structural reuseSwitch reuseTarget reuseParams flagType reference room fits
            consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions
            fastReorder zFresh
            (fun same => by
              intro _ _ _ _ bodyLowering valid avoids below unreserved _ _ _ _ _ located counts
                holds
              exact reuseBodyRecursive (same.trans (reuseCall.trans callEq))
                bodyLowering valid avoids below unreserved located counts holds.1)
            valid avoids below unreserved located counts holds.1)
      rw [projection_eq] at innerBlock ⊢
      exact LocatedEntryRelation.countedProjectionLetRecursive certificate composites_eq
        functionNames compatibility readValue readType
        (fun holds sourceRead projection => by
          have step := ResetReuseEntryHeldCells.write_first_kept (pending := read.fvarId)
            (cells := []) (fun _ member => absurd member List.not_mem_nil) reorder sub member
            sized positions readFresh
            (fun other inside => readFresh other (List.mem_append_left _ inside)) readTokenFresh
            readFlagFresh holds sourceRead projection
          rw [innerMasked]
          exact step)
        innerBlock)
  intro valid avoids below unreserved _ _ _ _ _ located counts holds
  exact block valid avoids below unreserved located counts
    ⟨⟨ResetCellsFact.nil_iff.mpr holds.1, fun _ _ => holds.2.1, holds.2.2.1⟩, holds.2.2.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime
