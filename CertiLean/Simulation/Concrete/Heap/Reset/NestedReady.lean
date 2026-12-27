/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Closure.ApplicationLet
public import CertiLean.Simulation.Concrete.Heap.HolderScalarReads
public import CertiLean.Simulation.Concrete.Heap.Reset.NestedChain

/-!
# The ready premise of reset blocks nested at every depth

* `NestedResetReadyWith … scalar …`: the static premises of a chain of nested reset blocks. `held`
  is the innermost block, whose body runs held steps before its reuse switch; `holder` is a block
  whose body reads the fields of a holder, its object fields and, when `scalar = true`, its scalar
  fields (`HolderScalarReads`), and runs a nested block of that holder, given
  `NestedResetReadyWith` of that inner block at the token, flag and field locals of this block.
  `NestedResetReady` is the case `scalar = false`, whose holders read object fields only.
* `NestedResetSimulationSplit.of_extra_imp`: a simulation at a weaker block premise is one at a
  stronger one.
* `NestedResetReadyWith.simulation`: every block of `NestedResetReadyWith` has
  `NestedResetSimulationSplit` at its entry facts, a further entry premise `extra` that the field
  reads and the entry steps of the chain keep and a further premise `bodyExtra` of the reuse bodies
  that `extra` implies and the steps of the chain keep, from every headroom below `2 ^ 31 - 1`, for
  every frame, list of open reuse cells named by it, kept fact and continuation, by induction on
  the chain: `NestedResetSimulationWith.held` at `bodyExtra` for the innermost block,
  `NestedResetSimulationSplit.holder` with
  `LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith` for its field reads for each
  enclosing block. When `scalar = true` it asks the getter members of the program and that `extra`
  gives `ScalarHeapReady`, which the scalar reads need.
* `NestedResetReady.simulation`: the same with `NestedResetSimulation` at `scalar = false`, the case
  `extra := fun _ _ _ => True` (`NestedResetSimulationWith.true_iff`).

So one premise and one proof cover every nesting depth, for every program, runtime and context.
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
`NestedResetReadyWith … caller scalar headroom outerToken outerFlag outerMasked guarded origin
released masked indices owned pre block bodyJoins bodyHeadroom bodyHeld body`: the reset block
`block` of the field locals `masked` at `indices` of `origin`, released as `released`, in the body
of an enclosing reset block with the token `outerToken`, flag `outerFlag` and field locals
`outerMasked`, with the guarded locals `guarded` of the blocks around it and the owned locals
`origin :: owned`, has the static premises of a simulation from `headroom` under every join
environment `joins` at the fact `pre`, whose reuse body is `body` under `bodyJoins joins` from
`bodyHeadroom` at the owned locals `bodyHeld`.

* `held`: the innermost block, with the premises of `NestedResetSimulation.held` that name no
  frame, open cell, kept fact, continuation or bound of the headroom, at any fact `pre`.
* `holder`: a block whose body reads the fields of the holder `innerOrigin` (`reads`, which bind no
  name of the token, flag, field, guarded, enclosing or owned locals, and read a scalar field only
  when `scalar = true`) and then runs the nested block
  `innerBlock` of that holder, whose reuse body is the reuse switch of this block (`inner`, at the
  token, flag and field locals of this block), with the premises of
  `NestedResetSimulation.holder` that name no frame, open cell, kept fact, continuation or bound of
  the headroom, at the
  fact `HolderFields innerOrigin count` and the fact `innerPre` of the inner block, which each
  write of a local named by no local of `masked ++ owned` and each count erasure keep.
-/
inductive NestedResetReadyWith {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) (primitives : Runtime.Primitives)
    (directContext : Direct.Context) (caller : Clight.Function) (scalar : Bool) :
    Nat → FVarId → FVarId → List FVarId → List FVarId → FVarId → List (FVarId × Nat) →
      List FVarId → List Nat → List FVarId → (CertiLean.Runtime.State → Prop) →
      Code .impure → (JoinEnv → JoinEnv) → Nat → List FVarId → Code .impure → Prop where
  /-- The innermost block, whose body runs held steps before its reuse switch. -/
  | held {headroom : Nat}
      {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
      {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
      {owned : List FVarId} {indices : List Nat}
      {outerMasked guarded : List FVarId} {outerToken outerFlag : FVarId}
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
      (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
        other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
        ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
      (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
        other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
        ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {held : List FVarId} {cost : Nat}
      (steps :
        ResetHeldReady certified program runtime primitives directContext caller
          (fun _ => none) token.fvarId flag.fvarId
          (sw.masked ++ ((guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned))
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
          [] (sw.masked ++ owned) decl.value held cost)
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
      NestedResetReadyWith certified program runtime primitives directContext caller scalar
        (headroom + cost + sw.masked.length) outerToken outerFlag outerMasked guarded sw.origin
        sw.released sw.masked indices owned pre (.jp decl next)
        (fun joins => (joins.insert decl).insert reuseJoin) headroom (z.fvarId :: restOwned)
        reuseJoin.value
  /-- A block whose body reads the fields of a holder and runs a nested block of that holder. -/
  | holder {headroom : Nat}
      {fuel : Nat} {decl : FunDecl .impure} {next : Code .impure}
      {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
      {owned : List FVarId} {indices : List Nat}
      {outerMasked guarded : List FVarId} {outerToken outerFlag : FVarId}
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
      (outerFresh : ∀ other ∈ outerToken :: outerFlag :: outerMasked, other.name ≠ sw.check.name ∧
        other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
        ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
      (guardedFresh : ∀ other ∈ guarded, other.name ≠ sw.check.name ∧
        other.name ≠ token.fvarId.name ∧ other.name ≠ flag.fvarId.name ∧
        ∀ pair ∈ sw.released, other.name ≠ pair.1.name)
      {lets : List (LetDecl .impure)} {innerBlock : Code .impure} {innerOrigin : FVarId}
      {innerReleased holderPairs : List (FVarId × Nat)} {innerMasked innerOwned : List FVarId}
      {innerIndices : List Nat} {count : Nat} {innerPre : CertiLean.Runtime.State → Prop}
      (bodyValue :
        decl.value = lets.foldr (fun declaration code => .let declaration code) innerBlock)
      (reads :
        HolderScalarReads innerOrigin lets holderPairs [] [] innerReleased innerMasked
          innerIndices)
      (scalarAllowed :
        (∃ declaration ∈ lets, ∃ wordIndex offset,
          declaration.value = .sproj wordIndex offset innerOrigin) → scalar = true)
      (nonempty : lets ≠ [])
      (positions : (holderPairs.map Prod.snd).Perm (List.range count))
      (readsFresh : ∀ declaration ∈ lets, ∀ other ∈ token.fvarId :: flag.fvarId ::
        (sw.masked ++ ((guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned)),
        other.name ≠ declaration.fvarId.name)
      (innerPreWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
          {value : CertiLean.Runtime.Value}, innerPre state →
        (∀ other ∈ sw.masked ++ owned, other.name ≠ localId.name) →
          innerPre (state.write localId value))
      (innerPreErasure : ∀ {state later : CertiLean.Runtime.State}, innerPre state →
        later.CountErasure state → innerPre later)
      (holderReorder : (sw.masked ++ owned).Perm (innerOrigin :: innerOwned))
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {innerBodyJoins : JoinEnv → JoinEnv} {innerBodyHeadroom : Nat}
      {innerBodyHeld : List FVarId}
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
      (inner :
        NestedResetReadyWith certified program runtime primitives directContext caller scalar
          headroom token.fvarId flag.fvarId sw.masked
          ((guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned) innerOrigin
          innerReleased innerMasked innerIndices innerOwned innerPre innerBlock innerBodyJoins
          innerBodyHeadroom innerBodyHeld
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))) :
      NestedResetReadyWith certified program runtime primitives directContext caller scalar
        (headroom + sw.masked.length) outerToken outerFlag outerMasked guarded sw.origin
        sw.released sw.masked indices owned
        (fun state => HolderFields innerOrigin count state ∧ innerPre state) (.jp decl next)
        (fun joins => (innerBodyJoins (joins.insert decl)).insert reuseJoin) innerBodyHeadroom
        (z.fvarId :: restOwned) reuseJoin.value

/-- `NestedResetReady`: `NestedResetReadyWith` at `scalar = false`, a chain whose holders read
object fields only. -/
abbrev NestedResetReady {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) (primitives : Runtime.Primitives)
    (directContext : Direct.Context) (caller : Clight.Function) :
    Nat → FVarId → FVarId → List FVarId → List FVarId → FVarId → List (FVarId × Nat) →
      List FVarId → List Nat → List FVarId → (CertiLean.Runtime.State → Prop) →
      Code .impure → (JoinEnv → JoinEnv) → Nat → List FVarId → Code .impure → Prop :=
  NestedResetReadyWith certified program runtime primitives directContext caller false

/-- The reuse body of a block of `NestedResetReadyWith` is ready from at most the headroom of the
block, for every chain: the innermost block adds the cost of its steps and its field locals, and
each enclosing block its field locals. -/
theorem NestedResetReadyWith.bodyHeadroom_le {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function} {scalar : Bool}
    {headroom : Nat} {outerToken outerFlag origin : FVarId}
    {outerMasked guarded masked owned bodyHeld : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {pre : CertiLean.Runtime.State → Prop} {block body : Code .impure}
    {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat}
    (ready :
      NestedResetReadyWith certified program runtime primitives directContext caller scalar
        headroom outerToken outerFlag outerMasked guarded origin released masked indices owned pre
        block bodyJoins bodyHeadroom bodyHeld body) :
    bodyHeadroom ≤ headroom := by
  induction ready with
  | held => omega
  | holder => omega

/-- `NestedResetSimulationSplit` is antitone in its block premise, for every program, runtime,
context, frame, list of locals, list of indices, fact and pair of premises: a simulation at a block
premise `weaker` that `extra` implies is one at `extra`, with the same reuse body premise
(`LocatedRecursiveWith.of_entryPremises_imp`). -/
theorem NestedResetSimulationSplit.of_extra_imp
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {primitives : Runtime.Primitives} {projectionIds : ProjectionHeaderClight.Identifiers}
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
    {bodyHeld : List FVarId} {body : Code .impure}
    {extra weaker bodyExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (implies :
      ∀ allocation sourceState targetMemory,
        extra allocation sourceState targetMemory → weaker allocation sourceState targetMemory)
    (simulation :
      NestedResetSimulationSplit program runtime primitives projectionIds directContext lowered
        functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
        sourceJoins sourceResult resultRelation root headroom frame held outerMasked outerIndices
        outerSize outerToken outerFlag cells blockFacts keep block clightTail bodyJoins bodyHeadroom
        bodyHeld body weaker bodyExtra) :
    NestedResetSimulationSplit program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      sourceJoins sourceResult resultRelation root headroom frame held outerMasked outerIndices
      outerSize outerToken outerFlag cells blockFacts keep block clightTail bodyJoins bodyHeadroom
      bodyHeld body extra bodyExtra :=
  fun reuseBody => LocatedRecursiveWith.of_entryPremises_imp
    (fun _ _ _ all premise member => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact all _ List.mem_cons_self
      · exact all _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact implies _ _ _
          (all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
    (simulation reuseBody)

section NestedResetReadySimulation

open CertiLean.EmitC.GeneratedMain

open CertiLean.EmitC.RuntimeRefinement

open CertiLean.EmitC.SemanticBridge

open CertiLean.CompCert.V318.Concrete.Laws

variable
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
    {functionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}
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
    {sourceResult : ExecResult (Runtime.model primitives)}
    (constructorIncludes : ConstructorRuntimeLayer.Includes runtime program ids.release.projection)
    (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
    (objectSetHeader :
      Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (tagHeader :
      SetTagHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
    (setters : ScalarSetters program runtimeHeader)
    (littleEndian : primitives.byteOrder = .little)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)

include projection_eq certificate composites_eq includes decrementRefinement checkedProgramInput
    directTarget exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames
    compatibility argumentsEnvironment header structural constructorIncludes setterIncludes
    objectSetHeader tagHeader setters littleEndian literalRefinement

/--
**Nested reset blocks at every depth, under a further entry premise.** A reset block with
`NestedResetReadyWith … scalar …` has `NestedResetSimulationSplit … extra bodyExtra` from every
`headroom` with `1 + headroom < 2 ^ 31`, under the facts and for every frame, list of open cells,
fact `keep`, continuation, Clight tail, list of field indices and field count of
`NestedResetReady.simulation`, for every premise `extra` that the field reads and the entry steps
keep and every premise `bodyExtra` that `extra` implies and the held steps and the reuse switches
keep (the laws of `NestedResetSimulationWith.held`), and when `scalar = true` the getter members of
the program and `ScalarHeapReady` from `extra`: by induction, `NestedResetSimulationWith.held` at
`bodyExtra` for the innermost block (`NestedResetSimulationSplit.of_extra_imp`) and
`NestedResetSimulationSplit.holder` for each enclosing block, whose field reads, which read a
scalar field only when `scalar = true` (`scalarAllowed`), are
`LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith`.
-/
theorem NestedResetReadyWith.simulation
    {extra bodyExtra : BlockAllocation → CertiLean.Runtime.State → Memory.State → Prop}
    (extraLetAssign : KeepsLetAssign extra) (extraJump : KeepsJump extra)
    (extraIncrement : KeepsIncrementZero extra) (extraDecrement : KeepsDecrement extra)
    (extraRelease : KeepsRelease extra) (extraPreserve : KeepsPreserveTarget extra)
    (extraImp :
      ∀ allocation state memory, extra allocation state memory → bodyExtra allocation state memory)
    (bodyLetAssign : KeepsLetAssign bodyExtra) (bodyJump : KeepsJump bodyExtra)
    (bodyIncrement : KeepsIncrementZero bodyExtra) (bodyDecrement : KeepsDecrement bodyExtra)
    (bodyRelease : KeepsRelease bodyExtra) (bodyPreserve : KeepsPreserveTarget bodyExtra)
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
    (bodyBox :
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
            bodyExtra allocation sourceState targetMemory →
              bodyExtra execution.targetExecution.runtimeOutcome.laterAllocation
                (evaluatedState.write declaration.fvarId value)
                execution.targetExecution.finalMemory)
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
    {scalar : Bool} (getters : scalar = true → GetterMembers program)
    (scalarReady :
      scalar = true → ∀ {allocation : BlockAllocation} {state : CertiLean.Runtime.State}
        {memory : Memory.State},
        extra allocation state memory → ScalarHeapReady allocation state memory)
    {headroom : Nat} {outerToken outerFlag origin : FVarId}
    {outerMasked guarded masked owned bodyHeld : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {pre : CertiLean.Runtime.State → Prop} {block body : Code .impure}
    {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat}
    (ready :
      NestedResetReadyWith certified program runtime primitives directContext lowered.function
        scalar headroom outerToken outerFlag outerMasked guarded origin released masked indices
        owned pre block bodyJoins bodyHeadroom bodyHeld body) :
    1 + headroom < 2 ^ 31 →
    ∀ {sourceJoins : JoinEnv} {frame : List CertiLean.Runtime.Value}
      {cells : List CertiLean.Runtime.Address},
      (∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame) →
      ∀ {keep : CertiLean.Runtime.State → Prop},
        (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
            {value : CertiLean.Runtime.Value}, keep state →
          (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value)) →
        (∀ {state later : CertiLean.Runtime.State}, keep state →
          (∀ id, later.read id = state.read id) →
          (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later) →
        (∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
            {wordIndex offset : Nat} {type : Expr}, keep source →
            CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
              source later → keep later) →
        (∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
            {index : Nat}, keep source →
            CertiLean.Runtime.USizeSet object index value source later → keep later) →
        ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
          {clightTail : List Clight.Statement} {outerIndices : List Nat} {outerSize : Nat},
          NestedResetSimulationSplit program runtime primitives ids.release.projection directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation
            reserved rootMemory sourceJoins sourceResult resultRelation root headroom frame
            (origin :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells
            (fun source => (ResetPositions origin released masked indices source ∧
              ObjectLocalsBoxed directContext (masked ++ owned) source) ∧ pre source)
            keep block clightTail (bodyJoins sourceJoins) bodyHeadroom bodyHeld body extra
            bodyExtra := by
  induction ready with
  | held switch params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct outerFresh guardedFresh steps reuseSwitch
      reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
      slowReorder allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh
      guardedReuseFresh ownedAllocFresh restKept =>
    intro bounded _ _ _ named _ keepWrite keepHeap keepScalar keepUSize _ _ _ _
    exact NestedResetSimulationSplit.of_extra_imp extraImp
      (NestedResetSimulationWith.held projection_eq certificate composites_eq includes
        decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
        incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
        structural switch params typed declarationType discriminantType releasedFresh
        checkReleased checkFresh tokenFresh flagFresh distinct named outerFresh guardedFresh
        keepWrite keepHeap keepScalar keepUSize constructorIncludes setterIncludes objectSetHeader
        tagHeader setters littleEndian steps literalRefinement reuseSwitch reuseTarget reuseParams
        flagType reference (by omega) (by omega) fits consumedArgs consumedTypes slowReorder
        allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh guardedReuseFresh
        ownedAllocFresh restKept bodyLetAssign bodyJump bodyIncrement bodyDecrement
        bodyRelease bodyPreserve bodyStore bodyConstructor bodyBox @bodySetTag
        @bodyObjectSet)
  | @holder blockHeadroom _ _ _ _ _ _ _ _ _ _ _ _ switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
      outerFresh guardedFresh
      _ _ _ _ _ _ _ _ _ innerPre bodyValue reads scalarAllowed nonempty positions readsFresh
      innerPreWrite
      innerPreErasure holderReorder _ _ _ _ _ _ _ _ _ _ _ _ _ reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder
      allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh guardedReuseFresh
      ownedAllocFresh restKept inner innerRecursive =>
    intro bounded _ _ _ named _ keepWrite keepHeap keepScalar keepUSize _ _ _ _
    have below := inner.bodyHeadroom_le
    exact NestedResetSimulationSplit.holder projection_eq certificate composites_eq includes
      decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
      incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
      structural switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct named outerFresh guardedFresh
      keepWrite keepHeap keepScalar keepUSize constructorIncludes setterIncludes objectSetHeader
      tagHeader setters littleEndian
      (fun holds fresh => ⟨holds.1.write (fresh _ (holderReorder.mem_iff.mpr List.mem_cons_self)),
        innerPreWrite holds.2 fresh⟩)
      (fun holds erasure => ⟨holds.1.of_countErasure erasure, innerPreErasure holds.2 erasure⟩)
      (fun {fact} factWrite {_} {_} nextRecursive => by
        rw [bodyValue]
        rw [projection_eq] at nextRecursive ⊢
        refine LocatedRecursiveWith.of_entryPremises_imp ?_
          (LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith
            reads nonempty positions certificate composites_eq
            (fun read => getters (scalarAllowed read)) functionNames compatibility littleEndian
            (fun read => scalarReady (scalarAllowed read)) extraLetAssign
            (headroom := blockHeadroom) (fact := fun state => fact state ∧ innerPre state)
            (fun declaration member {_} {_} holds =>
              ⟨factWrite holds.1 fun other inside => readsFresh declaration member other inside,
                innerPreWrite holds.2 fun other inside =>
                  readsFresh declaration member other <| List.mem_cons_of_mem _ <|
                    List.mem_cons_of_mem _ <| (List.mem_append.mp inside).elim
                      (List.mem_append_left _) fun inside =>
                        List.mem_append_right _ (List.mem_append_right _ inside)⟩)
            (LocatedRecursiveWith.of_entryPremises_imp ?_ nextRecursive))
        · intro _ _ _ all premise member
          have counts := all _ List.mem_cons_self
          have facts := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have extraHolds :=
            all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · exact counts
          · exact ⟨⟨facts.1, facts.2.2⟩, facts.2.1⟩
          · exact extraHolds
        · intro _ _ _ all premise member
          have counts := all _ List.mem_cons_self
          have facts := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have extraHolds :=
            all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · exact counts
          · exact ⟨facts.1.1, facts.2, facts.1.2⟩
          · exact extraHolds)
      holderReorder rfl reuseSwitch reuseTarget reuseParams flagType reference (by omega) fits
      consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
      zFresh reuseFresh guardedReuseFresh ownedAllocFresh restKept extraLetAssign extraJump
      extraIncrement extraDecrement extraRelease extraPreserve bodyJump bodyPreserve bodyStore
      bodyConstructor @bodySetTag @bodyObjectSet
      fun {_ _} named {_} keepWrite keepHeap keepScalar keepUSize {_ _} =>
        innerRecursive (by omega) named keepWrite keepHeap keepScalar keepUSize

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Nested reset blocks at every depth.** A reset block with `NestedResetReady` has
`NestedResetSimulation` from every `headroom` with `1 + headroom < 2 ^ 31` (which bounds the
headrooms of the inner blocks and of the reuse bodies, `NestedResetReadyWith.bodyHeadroom_le`) under
every join environment `sourceJoins`, with its
reuse body under `bodyJoins sourceJoins`, at its entry facts `ResetPositions origin released masked
indices`, `ObjectLocalsBoxed` of `masked ++ owned` and `pre`, at the owned locals `origin :: owned`,
for every frame, list `cells` of open reuse cells named by it, fact `keep` that each write of a
local named by no local of `guarded`, each step that keeps all reads and the objects at `cells`,
and each scalar and machine-word store keep, continuation, Clight tail, list of field indices and
field count of the enclosing block, under the facts of the program, runtime and context of
`NestedResetSimulation.held`: `NestedResetReadyWith.simulation` at `scalar = false` and
`extra := fun _ _ _ => True`, whose laws hold trivially, through
`NestedResetSimulationWith.true_iff`.
-/
theorem NestedResetReady.simulation
    {headroom : Nat} {outerToken outerFlag origin : FVarId}
    {outerMasked guarded masked owned bodyHeld : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {pre : CertiLean.Runtime.State → Prop} {block body : Code .impure}
    {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat}
    (ready :
      NestedResetReady certified program runtime primitives directContext lowered.function
        headroom outerToken outerFlag outerMasked guarded origin released masked indices owned
        pre block bodyJoins bodyHeadroom bodyHeld body) :
    1 + headroom < 2 ^ 31 →
    ∀ {sourceJoins : JoinEnv} {frame : List CertiLean.Runtime.Value}
      {cells : List CertiLean.Runtime.Address},
      (∀ cell ∈ cells, CertiLean.Runtime.Value.heap cell ∈ frame) →
      ∀ {keep : CertiLean.Runtime.State → Prop},
        (∀ {state : CertiLean.Runtime.State} {localId : FVarId}
            {value : CertiLean.Runtime.Value}, keep state →
          (∀ other ∈ guarded, other.name ≠ localId.name) → keep (state.write localId value)) →
        (∀ {state later : CertiLean.Runtime.State}, keep state →
          (∀ id, later.read id = state.read id) →
          (∀ cell ∈ cells, later.heap cell = state.heap cell) → keep later) →
        (∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
            {wordIndex offset : Nat} {type : Expr}, keep source →
            CertiLean.Runtime.ScalarSet primitives.byteOrder object wordIndex offset value type
              source later → keep later) →
        (∀ {source later : CertiLean.Runtime.State} {object value : CertiLean.Runtime.Value}
            {index : Nat}, keep source →
            CertiLean.Runtime.USizeSet object index value source later → keep later) →
        ∀ {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
          {clightTail : List Clight.Statement} {outerIndices : List Nat} {outerSize : Nat},
          NestedResetSimulation program runtime primitives ids.release.projection directContext
            lowered functionContinuation executionContinuation targetLocals rootAllocation
            reserved rootMemory sourceJoins sourceResult resultRelation root headroom frame
            (origin :: owned) outerMasked outerIndices outerSize outerToken outerFlag cells
            (fun source => (ResetPositions origin released masked indices source ∧
              ObjectLocalsBoxed directContext (masked ++ owned) source) ∧ pre source)
            keep block clightTail (bodyJoins sourceJoins) bodyHeadroom bodyHeld body :=
  fun bound {_ _ _} named {_} keepWrite keepHeap keepScalar keepUSize {_ _ _ _} =>
    NestedResetSimulationWith.true_iff.mp
      (NestedResetReadyWith.simulation projection_eq certificate composites_eq includes
        decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
        incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
        structural constructorIncludes setterIncludes objectSetHeader tagHeader setters
        littleEndian literalRefinement (extra := fun _ _ _ => True)
        (bodyExtra := fun _ _ _ => True)
        (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
        (by unfold KeepsIncrementZero; intros; trivial) (by unfold KeepsDecrement; intros; trivial)
        (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
        (fun _ _ _ held => held)
        (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
        (by unfold KeepsIncrementZero; intros; trivial) (by unfold KeepsDecrement; intros; trivial)
        (by unfold KeepsRelease; intros; trivial) (by unfold KeepsPreserveTarget; intros; trivial)
        (by unfold KeepsScalarStoreExtend; intros; trivial) (by intros; trivial)
        (by intros; trivial) (by intros; trivial) (by intros; trivial)
        (fun h => absurd h Bool.false_ne_true) (fun h => absurd h Bool.false_ne_true) ready bound
        named keepWrite keepHeap keepScalar keepUSize)

end NestedResetReadySimulation

end CertiLean.CompCert.V318.Concrete.Runtime
