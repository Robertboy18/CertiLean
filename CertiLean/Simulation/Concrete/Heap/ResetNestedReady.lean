/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.ResetNestedChain

/-!
# The ready premise of reset blocks nested at every depth

* `NestedResetReady`: the static premises of a chain of nested reset blocks. `held` is the
  innermost block, whose body runs held steps before its reuse switch; `holder` is a block whose
  body reads the fields of a holder and runs a nested block of that holder, given
  `NestedResetReady` of that inner block at the token, flag and field locals of this block.
* `NestedResetReady.simulation`: every block of `NestedResetReady` has `NestedResetSimulation`
  at its entry facts from every headroom below `2 ^ 31 - 1`, for every frame, list of open reuse
  cells named by it, kept fact and continuation, by induction on the chain: `NestedResetSimulation.held` for the innermost block,
  `NestedResetSimulation.holder` with
  `LocatedEntryRelation.countedHolderFieldsReadsGuarded` for its field reads for each enclosing
  block.

So one premise and one proof cover every nesting depth, for every program, runtime and context.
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
`NestedResetReady … caller headroom outerToken outerFlag outerMasked guarded origin released
masked indices owned pre block bodyJoins bodyHeadroom bodyHeld body`: the reset block
`block` of the field locals `masked` at `indices` of `origin`, released as `released`, in the body
of an enclosing reset block with the token `outerToken`, flag `outerFlag` and field locals
`outerMasked`, with the guarded locals `guarded` of the blocks around it and the owned locals
`origin :: owned`, has the static premises of a simulation from `headroom` under every join
environment `joins` at the fact `pre`, whose reuse body is `body` under `bodyJoins joins` from
`bodyHeadroom` at the owned locals `bodyHeld`.

* `held`: the innermost block, with the premises of `NestedResetSimulation.held` that name no
  frame, open cell, kept fact, continuation or bound of the headroom, at any fact `pre`.
* `holder`: a block whose body reads the fields of the holder `innerOrigin` (`reads`, which bind no
  name of the token, flag, field, guarded, enclosing or owned locals) and then runs the nested block
  `innerBlock` of that holder, whose reuse body is the reuse switch of this block (`inner`, at the
  token, flag and field locals of this block), with the premises of
  `NestedResetSimulation.holder` that name no frame, open cell, kept fact, continuation or bound of
  the headroom, at the
  fact `HolderFields innerOrigin count` and the fact `innerPre` of the inner block, which each
  write of a local named by no local of `masked ++ owned` and each count erasure keep.
-/
inductive NestedResetReady {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram) (runtime : Runtime.Interface) (primitives : Runtime.Primitives)
    (directContext : Direct.Context) (caller : Clight.Function) :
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
      NestedResetReady certified program runtime primitives directContext caller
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
        HolderReads innerOrigin lets holderPairs [] [] innerReleased innerMasked innerIndices)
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
        NestedResetReady certified program runtime primitives directContext caller
          headroom token.fvarId flag.fvarId sw.masked
          ((guarded ++ outerToken :: outerFlag :: outerMasked) ++ owned) innerOrigin
          innerReleased innerMasked innerIndices innerOwned innerPre innerBlock innerBodyJoins
          innerBodyHeadroom innerBodyHeld
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))) :
      NestedResetReady certified program runtime primitives directContext caller
        (headroom + sw.masked.length) outerToken outerFlag outerMasked guarded sw.origin
        sw.released sw.masked indices owned
        (fun state => HolderFields innerOrigin count state ∧ innerPre state) (.jp decl next)
        (fun joins => (innerBodyJoins (joins.insert decl)).insert reuseJoin) innerBodyHeadroom
        (z.fvarId :: restOwned) reuseJoin.value

/-- The reuse body of a block of `NestedResetReady` is ready from at most the headroom of the
block, for every chain: the innermost block adds the cost of its steps and its field locals, and
each enclosing block its field locals. -/
theorem NestedResetReady.bodyHeadroom_le {moduleName : Name} {declarationNames : Array Name}
    {output : String} {resolved : Resolve.FunctionSection}
    {runtimeBoundary : Resolve.RuntimeBoundary} {runtimeHeader : Program.HeaderBoundary}
    {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {caller : Clight.Function}
    {headroom : Nat} {outerToken outerFlag origin : FVarId}
    {outerMasked guarded masked owned bodyHeld : List FVarId} {released : List (FVarId × Nat)}
    {indices : List Nat} {pre : CertiLean.Runtime.State → Prop} {block body : Code .impure}
    {bodyJoins : JoinEnv → JoinEnv} {bodyHeadroom : Nat}
    (ready :
      NestedResetReady certified program runtime primitives directContext caller headroom
        outerToken outerFlag outerMasked guarded origin released masked indices owned pre block
        bodyJoins bodyHeadroom bodyHeld body) :
    bodyHeadroom ≤ headroom := by
  induction ready with
  | held => omega
  | holder => omega

open CertiLean.EmitC.GeneratedMain in
open CertiLean.EmitC.RuntimeRefinement in
open CertiLean.EmitC.SemanticBridge in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Nested reset blocks at every depth.** A reset block with `NestedResetReady` has
`NestedResetSimulation` from every `headroom` with `1 + headroom < 2 ^ 31` (which bounds the
headrooms of the inner blocks and of the reuse bodies, `NestedResetReady.bodyHeadroom_le`) under
every join environment `sourceJoins`, with its
reuse body under `bodyJoins sourceJoins`, at its entry facts `ResetPositions origin released masked
indices`, `ObjectLocalsBoxed` of `masked ++ owned` and `pre`, at the owned locals `origin :: owned`,
for every frame, list `cells` of open reuse cells named by it, fact `keep` that each write of a
local named by no local of `guarded`, each step that keeps all reads and the objects at `cells`,
and each scalar and machine-word store keep, continuation, Clight tail, list of field indices and
field count of the enclosing block, under the facts of the program, runtime and context of
`NestedResetSimulation.held`: by induction, `NestedResetSimulation.held` for the innermost block
and `NestedResetSimulation.holder` for each enclosing block, whose field reads are
`LocatedEntryRelation.countedHolderFieldsReadsGuarded`.
-/
theorem NestedResetReady.simulation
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
            keep block clightTail (bodyJoins sourceJoins) bodyHeadroom bodyHeld body := by
  induction ready with
  | held switch params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct outerFresh guardedFresh steps reuseSwitch
      reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
      slowReorder allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh
      guardedReuseFresh ownedAllocFresh restKept =>
    intro bounded _ _ _ named _ keepWrite keepHeap keepScalar keepUSize _ _ _ _
    exact NestedResetSimulation.held projection_eq certificate composites_eq includes
      decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
      incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
      structural switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct named outerFresh guardedFresh
      keepWrite keepHeap keepScalar keepUSize constructorIncludes setterIncludes objectSetHeader
      tagHeader setters littleEndian steps literalRefinement reuseSwitch reuseTarget reuseParams
      flagType reference (by omega) (by omega) fits consumedArgs consumedTypes slowReorder
      allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh guardedReuseFresh
      ownedAllocFresh restKept
  | holder switch params typed declarationType discriminantType releasedFresh checkReleased
      checkFresh tokenFresh flagFresh distinct outerFresh guardedFresh bodyValue reads nonempty
      positions readsFresh innerPreWrite innerPreErasure holderReorder reuseSwitch reuseTarget
      reuseParams flagType reference fits consumedArgs consumedTypes slowReorder
      allocFresh keptPairs storedPositions fastReorder zFresh reuseFresh guardedReuseFresh
      ownedAllocFresh restKept inner innerRecursive =>
    intro bounded _ _ _ named _ keepWrite keepHeap keepScalar keepUSize _ _ _ _
    have below := inner.bodyHeadroom_le
    exact NestedResetSimulation.holder projection_eq certificate composites_eq includes
      decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
      incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
      structural switch params typed declarationType discriminantType releasedFresh
      checkReleased checkFresh tokenFresh flagFresh distinct named outerFresh guardedFresh
      keepWrite keepHeap keepScalar keepUSize constructorIncludes setterIncludes objectSetHeader
      tagHeader setters littleEndian
      (fun holds fresh => ⟨holds.1.write (fresh _ (holderReorder.mem_iff.mpr List.mem_cons_self)),
        innerPreWrite holds.2 fresh⟩)
      (fun holds erasure => ⟨holds.1.of_countErasure erasure, innerPreErasure holds.2 erasure⟩)
      (fun {_} factWrite {_} {_} nextRecursive => by
        rw [bodyValue]
        exact LocatedEntryRelation.countedHolderFieldsReadsGuarded reads nonempty positions
          projection_eq certificate composites_eq functionNames compatibility readsFresh
          (fun declaration member {_} {_} holds => innerPreWrite holds fun other inside =>
            readsFresh declaration member other <| List.mem_cons_of_mem _ <|
              List.mem_cons_of_mem _ <| (List.mem_append.mp inside).elim
                (List.mem_append_left _) fun inside =>
                  List.mem_append_right _ (List.mem_append_right _ inside))
          factWrite nextRecursive)
      holderReorder rfl reuseSwitch reuseTarget reuseParams flagType reference (by omega) fits
      consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder
      zFresh reuseFresh guardedReuseFresh ownedAllocFresh restKept
      fun {_ _} named {_} keepWrite keepHeap keepScalar keepUSize {_ _} =>
        innerRecursive (by omega) named keepWrite keepHeap keepScalar keepUSize

end CertiLean.CompCert.V318.Concrete.Runtime
