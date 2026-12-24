/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.Joins

/-!
# Reset blocks nested at every depth: instances at depth two and from depth three on

`CoveredJoinsReadyWith.resetReuseNestedChain` takes a chain of nested reset blocks
(`NestedResetReady`) below the field reads of a reset block. Here its premises are met at depth two
by the premises of `CoveredJoinsReadyWith.resetReuseNestedHeld` whose inner reuse body is the outer
reuse switch, with any held steps `innerPre` in the inner block: the chain is the one block
`NestedResetReady.held` at no guarded local, with the fact `True` of the chain, which every write
and count erasure keep. So the new constructor has instances at every primitives and steps, and its
case of `CoveredJoinsReady.countedReturnRecursive` covers these blocks too, for every program.

At depth three and more, the chain is `NestedResetReady.holder` over any chain of the field local of
the block below the first reads: `chainOfNestedHolder` builds `resetReuseNestedChain` from the
premises of the holder block, any chain below it and the entry facts `HolderFields` of both holders,
for every program, primitives with the literal premise, frame, fact and chain.
-/

namespace CertiLeanTest.Heap.ResetNestedChainReady

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement
open CertiLean.EmitC.GeneratedMain
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}

/-- A reset block whose body, after the field reads `lets` of a masked local `h`, is the reset
block of `h`, whose inner reset body runs the held steps `innerPre` (cost `innerCost`) before the
inner reuse switch and whose inner reuse body is the outer reuse switch (`innerReuseValue`), is
`CoveredJoinsReadyWith.resetReuseNestedChain` with the chain `NestedResetReady.held` of that inner
block, from `headroom + innerCost + masked'.length + masked.length`, for every program, primitives
with the literal premise, frame, headroom, fact and steps. -/
theorem chainOfNestedHeld
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat} {resetCalls : Bool}
    {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
    (allowed : resetCalls = true) {fuel : Nat}
    {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
    {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
    {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
    {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
    {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
    {innerFuel : Nat} {innerDecl : FunDecl .impure} {innerNext : Code .impure}
    {innerSw : Source.Ownership.ResetSwitch} {innerToken innerFlag : Param .impure}
    {innerOwned : List FVarId} {innerIndices : List Nat}
    {innerReuseJoin : FunDecl .impure} {innerTypeName : Name} {innerResultType : Expr}
    {innerAlternatives : List (Alt .impure)} {innerRsw : Source.Ownership.ReuseSwitch}
    {innerReuseFuel : Nat} {innerZ : Param .impure}
    {innerConsumed innerRestOwned : List FVarId} {innerPairs : List (FVarId × Nat)}
    {lets : List (LetDecl .impure)} {holderPairs : List (FVarId × Nat)} {count : Nat}
    {innerHeld : List FVarId} {innerCost : Nat}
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
    (reuseSwitch :
      Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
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
    (innerSwitch :
      Source.Ownership.resetSwitchOf? innerFuel innerDecl innerNext = some innerSw)
    (innerParams : innerDecl.params.toList = [innerToken, innerFlag])
    (innerTyped : Source.Ownership.resetArmsTyped innerNext = true)
    (innerDeclarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        innerNext = .let declaration rest → declaration.type = ImpureType.uint8)
    (innerDiscriminantType : directContext.localType innerSw.check = some ImpureType.uint8)
    (innerReleasedFresh : ∀ pair ∈ innerSw.released, innerSw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned, other.name ≠ pair.1.name)
    (innerCheckReleased : ∀ pair ∈ innerSw.released, pair.1.name ≠ innerSw.check.name)
    (innerCheckFresh :
      ∀ other ∈ innerSw.masked ++ innerOwned, other.name ≠ innerSw.check.name)
    (innerTokenFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerToken.fvarId.name)
    (innerFlagFresh : ∀ other ∈ innerSw.masked ++ innerSw.origin :: innerOwned,
      other.name ≠ innerFlag.fvarId.name)
    (innerDistinct : innerToken.fvarId.name ≠ innerFlag.fvarId.name)
    (outerFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerSw.check.name ∧ other.name ≠ innerToken.fvarId.name ∧
        other.name ≠ innerFlag.fvarId.name ∧
        ∀ pair ∈ innerSw.released, other.name ≠ pair.1.name)
    (innerPre :
      ResetHeldReady certified program runtime primitives directContext caller (fun _ => none)
        innerToken.fvarId innerFlag.fvarId
        (innerSw.masked ++ ((token.fvarId :: flag.fvarId :: sw.masked) ++ innerOwned))
        (.jp innerReuseJoin
          (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩)))
        [] (innerSw.masked ++ innerOwned) innerDecl.value innerHeld innerCost)
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (innerReuseSwitch :
      Source.Ownership.reuseSwitchOf? innerReuseFuel innerToken.fvarId innerAlternatives =
        some innerRsw)
    (innerReuseTarget : innerRsw.target = innerReuseJoin.fvarId)
    (innerReuseParams : innerReuseJoin.params.toList = [innerZ])
    (innerFlagType : directContext.localType innerFlag.fvarId = some ImpureType.uint8)
    (innerReference :
      ¬(innerRsw.info.size = 0 && innerRsw.info.usize = 0 && innerRsw.info.ssize = 0))
    (innerFits : ∀ y ∈ innerRsw.scalars, ScalarSlotFits y.1)
    (innerConsumedArgs :
      innerRsw.args = innerConsumed.map fun id => (.fvar id : Arg .impure))
    (innerConsumedTypes :
      ∀ id ∈ innerConsumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (innerSlowReorder : innerHeld.Perm (innerConsumed ++ innerRestOwned))
    (innerAllocFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ innerSw.masked.zip innerIndices)
    (innerStoredPositions :
      (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm
        (List.range innerSw.size))
    (innerFastReorder :
      (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRestOwned)).Perm
        innerHeld)
    (innerZFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerZ.fvarId.name)
    (reuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
    (ownedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
    (restKept : ∀ id ∈ innerRestOwned, id ∈ innerOwned)
    (innerReuseValue :
      innerReuseJoin.value = .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId
        ⟨alternatives⟩)))
    (entry :
      ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
        ResetPositions sw.origin sw.released sw.masked indices state ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
        HolderFields innerSw.origin count state)
    (bodyReady :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom
        (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls
      (headroom + innerCost + innerSw.masked.length + sw.masked.length) fact (.jp decl next) := by
  have inner :=
    NestedResetReadyWith.held (scalar := false) (headroom := headroom) (guarded := [])
      (outerToken := token.fvarId) (outerFlag := flag.fvarId) (outerMasked := sw.masked)
      (pre := fun _ => True) innerSwitch innerParams innerTyped innerDeclarationType
      innerDiscriminantType innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh
      innerFlagFresh innerDistinct outerFresh (fun _ member => absurd member List.not_mem_nil)
      innerPre innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference
      innerFits innerConsumedArgs innerConsumedTypes innerSlowReorder
      innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder innerZFresh reuseFresh
      (fun _ member => absurd member List.not_mem_nil) ownedAllocFresh restKept
  rw [innerReuseValue] at inner
  exact .resetReuseNestedChain (innerPre := fun _ => True) allowed switch params typed
    declarationType discriminantType
    releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty
    positions readsFresh (fun _ _ => trivial) (fun _ _ => trivial) holderReorder inner
    literalRefinement reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
    consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
    (fun state holds => ⟨(entry state holds).1, (entry state holds).2, trivial⟩) bodyReady

/-- A reset block whose body, after the field reads `lets` of a masked local `h`, is a reset block
of `h` whose body, after the field reads of a field local `h'` of that block, runs any chain of
nested reset blocks of `h'` (`midInner`, at any depth), and whose reuse body is the outer reuse
switch (`midValue`), is `CoveredJoinsReadyWith.resetReuseNestedChain` with the chain
`NestedResetReady.holder` of the block of `h` over that chain, from
`midHeadroom + masked'.length + masked.length`, entered at `HolderFields h count`,
`HolderFields h' count'` and the fact of the chain below, for every program, primitives with the
literal premise, frame, headroom, fact, chain and steps: the blocks of every depth from three on
compose. -/
theorem chainOfNestedHolder
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers} {primitives : Runtime.Primitives}
    {directContext : Direct.Context} {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom : Nat} {resetCalls : Bool}
    {fact : CertiLean.Runtime.State → Prop} {fuel : Nat} {decl : FunDecl .impure}
    {next : Code .impure} {sw : Source.Ownership.ResetSwitch} {token flag : Param .impure}
    {owned : List FVarId} {indices : List Nat} {reuseJoin : FunDecl .impure} {typeName : Name}
    {resultType : Expr} {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch}
    {reuseFuel : Nat} {z : Param .impure} {consumed restOwned : List FVarId}
    {pairs : List (FVarId × Nat)} {lets : List (LetDecl .impure)}
    {holderPairs : List (FVarId × Nat)} {guarded : List FVarId} {count : Nat} {midHeadroom : Nat}
    {midFuel : Nat} {midDecl : FunDecl .impure} {midNext : Code .impure}
    {midSw : Source.Ownership.ResetSwitch} {midToken midFlag : Param .impure}
    {midOwned : List FVarId} {midIndices : List Nat} {midLets : List (LetDecl .impure)}
    {midInnerBlock : Code .impure} {midInnerOrigin : FVarId}
    {midInnerReleased midHolderPairs : List (FVarId × Nat)}
    {midInnerMasked midInnerOwned : List FVarId} {midInnerIndices : List Nat} {midCount : Nat}
    {midInnerPre : CertiLean.Runtime.State → Prop} {midReuseJoin : FunDecl .impure}
    {midTypeName : Name} {midResultType : Expr} {midAlternatives : List (Alt .impure)}
    {midRsw : Source.Ownership.ReuseSwitch} {midReuseFuel : Nat} {midZ : Param .impure}
    {midConsumed midRestOwned : List FVarId} {midPairs : List (FVarId × Nat)}
    {midInnerBodyJoins : JoinEnv → JoinEnv} {midInnerBodyHeadroom : Nat}
    {midInnerBodyHeld : List FVarId}
    (allowed : resetCalls = true)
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
    (value :
      decl.value = lets.foldr (fun declaration code => .let declaration code) (.jp midDecl midNext))
    (reads :
      HolderReads midSw.origin lets holderPairs [] [] midSw.released midSw.masked midIndices)
    (nonempty : lets ≠ [])
    (positions : (holderPairs.map Prod.snd).Perm (List.range count))
    (readsFresh : ∀ declaration ∈ lets,
      ∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ owned),
        other.name ≠ declaration.fvarId.name)
    (innerPreWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value},
        (HolderFields midInnerOrigin midCount state ∧ midInnerPre state) →
      (∀ other ∈ sw.masked ++ owned, other.name ≠ localId.name) →
        HolderFields midInnerOrigin midCount (state.write localId value) ∧
        midInnerPre (state.write localId value))
    (holderReorder : (sw.masked ++ owned).Perm (midSw.origin :: midOwned))
    (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (reuseSwitch :
      Source.Ownership.reuseSwitchOf? reuseFuel token.fvarId alternatives = some rsw)
    (reuseTarget : rsw.target = reuseJoin.fvarId)
    (reuseParams : reuseJoin.params.toList = [z])
    (flagType : directContext.localType flag.fvarId = some ImpureType.uint8)
    (reference : ¬(rsw.info.size = 0 && rsw.info.usize = 0 && rsw.info.ssize = 0))
    (fits : ∀ y ∈ rsw.scalars, ScalarSlotFits y.1)
    (consumedArgs : rsw.args = consumed.map fun id => (.fvar id : Arg .impure))
    (consumedTypes :
      ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (slowReorder : (midZ.fvarId :: midRestOwned).Perm (consumed ++ restOwned))
    (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
    (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
    (storedPositions :
      (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
    (fastReorder :
      (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm
        (midZ.fvarId :: midRestOwned))
    (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
    (entry :
      ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
        ResetPositions sw.origin sw.released sw.masked indices state ∧
        ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
        HolderFields midSw.origin count state ∧
          (HolderFields midInnerOrigin midCount state ∧ midInnerPre state))
    (bodyReady :
      CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls midInnerBodyHeadroom
        (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value)
    (midSwitch : Source.Ownership.resetSwitchOf? midFuel midDecl midNext = some midSw)
    (midParams : midDecl.params.toList = [midToken, midFlag])
    (midTyped : Source.Ownership.resetArmsTyped midNext = true)
    (midDeclarationType :
      ∀ {declaration : LetDecl .impure} {rest : Code .impure},
        midNext = .let declaration rest → declaration.type = ImpureType.uint8)
    (midDiscriminantType : directContext.localType midSw.check = some ImpureType.uint8)
    (midReleasedFresh : ∀ pair ∈ midSw.released, midSw.origin.name ≠ pair.1.name ∧
      ∀ other ∈ midSw.masked ++ midSw.origin :: midOwned, other.name ≠ pair.1.name)
    (midCheckReleased : ∀ pair ∈ midSw.released, pair.1.name ≠ midSw.check.name)
    (midCheckFresh : ∀ other ∈ midSw.masked ++ midOwned, other.name ≠ midSw.check.name)
    (midTokenFresh :
      ∀ other ∈ midSw.masked ++ midSw.origin :: midOwned, other.name ≠ midToken.fvarId.name)
    (midFlagFresh :
      ∀ other ∈ midSw.masked ++ midSw.origin :: midOwned, other.name ≠ midFlag.fvarId.name)
    (midDistinct : midToken.fvarId.name ≠ midFlag.fvarId.name)
    (midOuterFresh :
      ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked, other.name ≠ midSw.check.name ∧
      other.name ≠ midToken.fvarId.name ∧ other.name ≠ midFlag.fvarId.name ∧
      ∀ pair ∈ midSw.released, other.name ≠ pair.1.name)
    (midGuardedFresh : ∀ other ∈ guarded, other.name ≠ midSw.check.name ∧
      other.name ≠ midToken.fvarId.name ∧ other.name ≠ midFlag.fvarId.name ∧
      ∀ pair ∈ midSw.released, other.name ≠ pair.1.name)
    (midBodyValue :
      midDecl.value = midLets.foldr (fun declaration code => .let declaration code) midInnerBlock)
    (midReads :
      HolderReads midInnerOrigin midLets midHolderPairs [] [] midInnerReleased midInnerMasked
        midInnerIndices)
    (midNonempty : midLets ≠ [])
    (midPositions : (midHolderPairs.map Prod.snd).Perm (List.range midCount))
    (midReadsFresh : ∀ declaration ∈ midLets, ∀ other ∈ midToken.fvarId :: midFlag.fvarId ::
      (midSw.masked ++ ((guarded ++ token.fvarId :: flag.fvarId :: sw.masked) ++ midOwned)),
      other.name ≠ declaration.fvarId.name)
    (midInnerPreWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
        {value : CertiLean.Runtime.Value}, midInnerPre state →
      (∀ other ∈ midSw.masked ++ midOwned, other.name ≠ localId.name) →
        midInnerPre (state.write localId value))
    (midInnerPreErasure : ∀ {state later : CertiLean.Runtime.State}, midInnerPre state →
      later.CountErasure state → midInnerPre later)
    (midHolderReorder : (midSw.masked ++ midOwned).Perm (midInnerOrigin :: midInnerOwned))
    (midReuseSwitch :
      Source.Ownership.reuseSwitchOf? midReuseFuel midToken.fvarId midAlternatives = some midRsw)
    (midReuseTarget : midRsw.target = midReuseJoin.fvarId)
    (midReuseParams : midReuseJoin.params.toList = [midZ])
    (midFlagType : directContext.localType midFlag.fvarId = some ImpureType.uint8)
    (midReference : ¬(midRsw.info.size = 0 && midRsw.info.usize = 0 && midRsw.info.ssize = 0))
    (midFits : ∀ y ∈ midRsw.scalars, ScalarSlotFits y.1)
    (midConsumedArgs : midRsw.args = midConsumed.map fun id => (.fvar id : Arg .impure))
    (midConsumedTypes :
      ∀ id ∈ midConsumed, ∃ type, directContext.localType id = some type ∧
        Direct.isObjectType type = true)
    (midSlowReorder : midInnerBodyHeld.Perm (midConsumed ++ midRestOwned))
    (midAllocFresh : ∀ other ∈ midRestOwned, other.name ≠ midRsw.alloc.fvarId.name)
    (midKeptPairs : ∀ pair ∈ midPairs, pair ∈ midSw.masked.zip midIndices)
    (midStoredPositions :
      (midRsw.stores.map Prod.fst ++ midPairs.map Prod.snd).Perm (List.range midSw.size))
    (midFastReorder :
      (reuseStoredLocals midRsw.stores ++ (midPairs.map Prod.fst ++ midRestOwned)).Perm
        midInnerBodyHeld)
    (midZFresh : ∀ other ∈ midRestOwned, other.name ≠ midZ.fvarId.name)
    (midReuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
      other.name ≠ midRsw.alloc.fvarId.name ∧ other.name ≠ midZ.fvarId.name)
    (midGuardedReuseFresh : ∀ other ∈ guarded,
      other.name ≠ midRsw.alloc.fvarId.name ∧ other.name ≠ midZ.fvarId.name)
    (midOwnedAllocFresh : ∀ other ∈ midOwned, other.name ≠ midRsw.alloc.fvarId.name)
    (midRestKept : ∀ id ∈ midRestOwned, id ∈ midOwned)
    (midInner :
      NestedResetReady certified program runtime primitives directContext caller
        midHeadroom midToken.fvarId midFlag.fvarId midSw.masked
        ((guarded ++ token.fvarId :: flag.fvarId :: sw.masked) ++ midOwned) midInnerOrigin
        midInnerReleased midInnerMasked midInnerIndices midInnerOwned midInnerPre midInnerBlock
        midInnerBodyJoins midInnerBodyHeadroom midInnerBodyHeld
        (.jp midReuseJoin
          (.cases (.mk midTypeName midResultType midFlag.fvarId ⟨midAlternatives⟩))))
    (midValue :
      midReuseJoin.value =
        .jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))) :
    CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom resetCalls
      (midHeadroom + midSw.masked.length + sw.masked.length) fact (.jp decl next) := by
  have mid :=
    NestedResetReadyWith.holder (scalar := false) (headroom := midHeadroom) (guarded := guarded)
      (outerToken := token.fvarId) (outerFlag := flag.fvarId) (outerMasked := sw.masked)
      midSwitch midParams midTyped midDeclarationType midDiscriminantType midReleasedFresh
      midCheckReleased midCheckFresh midTokenFresh midFlagFresh midDistinct midOuterFresh
      midGuardedFresh midBodyValue (.ofReads midReads) (fun read => absurd read midReads.not_sproj)
      midNonempty midPositions midReadsFresh midInnerPreWrite
      midInnerPreErasure midHolderReorder midReuseSwitch midReuseTarget midReuseParams midFlagType
      midReference midFits midConsumedArgs midConsumedTypes midSlowReorder midAllocFresh
      midKeptPairs midStoredPositions midFastReorder midZFresh midReuseFresh midGuardedReuseFresh
      midOwnedAllocFresh midRestKept midInner
  rw [midValue] at mid
  exact .resetReuseNestedChain allowed switch params typed declarationType discriminantType
    releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value reads nonempty
    positions readsFresh innerPreWrite
    (fun ⟨holds, pre⟩ erasure => ⟨holds.of_countErasure erasure, midInnerPreErasure pre erasure⟩)
    holderReorder mid literalRefinement reuseSwitch reuseTarget reuseParams flagType reference fits
    consumedArgs consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh
    entry bodyReady

end CertiLeanTest.Heap.ResetNestedChainReady
