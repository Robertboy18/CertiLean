/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import CertiLean.Simulation.Concrete.Heap.Covered.Joins
import CertiLean.Simulation.Concrete.Heap.Counted.ScalarProj
import CertiLean.Simulation.Concrete.Closure.RefCountWith
import CertiLean.Simulation.Contract.OwnedBigRun
import CertiLean.Simulation.Concrete.Heap.HolderScalarReads
import CertiLean.Simulation.Concrete.Heap.ScalarHeapKeeps

/-!
# Covered bodies after scalar field reads

A function body often reads scalar fields of an owned object (`let y := sproj[n, k] x`) before a
body of the covered route with join points (`CoveredJoinsReady`), as Lean's structure update
`{ r with text := s }` does to copy the scalar fields of `r` into a fresh object. A scalar read
needs the scalar areas of the constructor objects of the source heap related to the target memory
(`ScalarHeapReady`), which the covered route does not carry.

* `CoveredScalarJoinsReady`: a `CoveredJoinsReadyWith` body with no call in a reset block
  (`resetCalls = false`) after `sproj`, object `oproj` and scalar `unbox` lets in any order, each
  with a fact transport across the write of its local.
* `CoveredScalarJoinsReady.countedReturnRecursiveWith`: such a body has the counted simulation of
  `CoveredJoinsReady.countedReturnRecursive` under the further entry premise `ScalarHeapReady`:
  each `sproj` let is `LocatedEntryRelation.countedScalarProjectionLetRecursiveWith`, each
  `oproj` let `LocatedEntryRelation.countedProjectionLetRecursiveWith` and each `unbox` let
  `LocatedEntryRelation.countedUnboxLetRecursiveWith`, all at
  `extra := ScalarHeapReady`, and the covered body after them drops the premise
  (`LocatedRecursiveWith.of_entryPremises_imp`).
* `CoveredScalarJoinsReadyWith` and its `countedReturnRecursiveWith`: the same at `resetCalls`,
  so that the reset blocks after the reads may hold the steps that `resetHeldSteps` takes, under
  the laws `ResetCallLaws` of the calls when `resetCalls = true`, and that, when
  `resetCalls = true`, the reads may be followed by a `cases` on a byte emitted as an `if` whose
  arms are such bodies again (`scalarCases`, by `LocatedRecursiveWith.scalarIfJoins`), and
  the reads may be followed by a nonpersistent `inc` before such a body again (`increment`, by
  `LocatedEntryRelation.countedIncRecursiveWith` at `ScalarHeapReady.keepsIncrementZero`);
  `CoveredScalarJoinsReady.toWith` and `CoveredScalarJoinsReady.ofWith` identify the case
  `resetCalls = false` with `CoveredScalarJoinsReady`.
* `CoveredScalarJoinsReadyWith.resetHolderLiterals`: at `resetCalls = true`, a reset block whose
  body reads object and scalar fields of a masked local (`HolderScalarReads`) before the reset
  block of that local, whose inner reset body runs `let`s of unboxed scalar literals, boxed
  scalars and allocating constructors before its reuse switch and whose inner reuse body runs the
  steps of `ResetHeldReady` before the outer reuse switch;
  its simulation is `JumpStructuralEnvironment.countedCoveredResetHolderLiteralsJoinWith`
  at `extra := ScalarHeapReady`, with the reads
  `LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith`, the laws of
  `ScalarHeapReady` for the steps of both blocks, and the inner reuse body
  `LocatedEntryRelation.countedResetHeldCountedRecursive` with `z'` known counted, followed by
  `LocatedEntryRelation.countedHeldReuseJoinCountedRecursive`.

It holds for every program, function, fact and body.
-/
namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Correspondence
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation
open CertiLean.EmitC.RuntimeRefinement

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}

/-- `CoveredScalarJoinsReady … returnType caller signatures frame finalHeadroom headroom fact code`:
`code` is a body that is ready for the covered route with no call in a reset block
(`CoveredJoinsReadyWith` at `resetCalls = false`) at `fact`, or a
`let y := sproj[n, k] x` whose result type is the expression of the scalar field type `fieldType`
(`typed`), with `k` a multiple of the field's width (`aligned`) and `8 * n + k < 2 ^ 32` (`fit`),
whose read and the write of `y` give `nextFact` from `fact` (`factWrite`), before a body that is
ready at `nextFact`, or a `let y := x.i` (`oproj`) whose result type is an object type, whose
projection and the write of `y` give `nextFact` from `fact` (`factWrite`), before a body that is
ready at `nextFact`, or a `let y := unbox x` at a type of `ScalarUnbox` (`scalar`), under the boxing
refinement of the primitives (`boxing`), whose evaluation and the write of `y` give `nextFact` from
`fact` (`factWrite`), before a body that is ready at `nextFact`. -/
inductive CoveredScalarJoinsReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat) :
    Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop where
  /-- A body that is ready for the covered route at `fact`. -/
  | joins {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
      (ready :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom false headroom fact code) :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact code
  /-- A scalar field read before a body that is ready at `nextFact`. -/
  | scalarProjection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {wordIndex offset : Nat}
      {objectId : FVarId} {fieldType : ScalarFieldType}
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source →
            EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              value →
              nextFact (source.write declaration.fvarId value))
      (nextReady :
        CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom nextFact next) :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact (.let declaration next)
  /-- An object field read before a body that is ready at `nextFact`. -/
  | projection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
          fact source → source.read objectId = some object →
            CertiLean.Runtime.ObjectProjection index object source source result →
            nextFact (source.write declaration.fvarId result))
      (nextReady :
        CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom nextFact next) :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact (.let declaration next)
  /-- A scalar unbox `let y := unbox x` at a type of `ScalarUnbox` (`scalar`), under the boxing
  refinement of the primitives (`boxing`), whose evaluation and the write of `y` give `nextFact`
  from `fact` (`factWrite`), before a body that is ready at `nextFact`. -/
  | unbox {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
      {surface : Surface.CType} {destinationClightType : Clight.CType}
      (valueShape : declaration.value = .unbox valueId)
      (scalar : ScalarUnbox declaration.type surface destinationClightType)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source →
            EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              value →
              nextFact (source.write declaration.fvarId value))
      (nextReady :
        CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom nextFact next) :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact
        (.let declaration next)

/-- `CoveredScalarJoinsReadyWith … returnType caller signatures frame finalHeadroom resetCalls
headroom fact code`: `CoveredScalarJoinsReady` with the body after the reads ready for the covered
route at `resetCalls` (`CoveredJoinsReadyWith … resetCalls`), so that at `resetCalls = true` its
reset blocks may hold the steps that `resetHeldSteps` takes (call `let`s, nullary constructors,
releases): `code` is such a body at `fact`, or a scalar field read `let y := sproj[n, k] x`
(`typed`, `aligned`, `fit`, `factWrite`), an object field read `let y := x.i` (`objectType`,
`factWrite`) or a scalar unbox `let y := unbox x` (`scalar`, `boxing`, `factWrite`) before a body
that is ready at `nextFact`, or, when `resetCalls = true`, a `cases` on a local of type `UInt8`
emitted as an `if` whose arms are ready at `fact`, a reset block whose holder's reads and inner
reset block run unboxed literals before the held steps (`resetHolderLiterals`), or a chain of reset
blocks nested at any depth whose holders may read scalar fields (`resetNestedChain`). -/
inductive CoveredScalarJoinsReadyWith
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (caller : Clight.Function)
    (signatures : Name → Option (CountedSignature certified program runtime))
    (frame : List CertiLean.Runtime.Value)
    (finalHeadroom : Nat) (resetCalls : Bool) :
    Nat → (CertiLean.Runtime.State → Prop) → Code .impure → Prop where
  /-- A body that is ready for the covered route at `fact` and `resetCalls`. -/
  | joins {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
      (ready :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom fact code) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact code
  /-- A scalar field read before a body that is ready at `nextFact`. -/
  | scalarProjection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {wordIndex offset : Nat}
      {objectId : FVarId} {fieldType : ScalarFieldType}
      (valueShape : declaration.value = .sproj wordIndex offset objectId)
      (typed : fieldType.supported.expr = declaration.type)
      (aligned : offset % Memory.chunkSize (ScalarSetRuntimeLayer.valueChunk fieldType) = 0)
      (fit : 8 * wordIndex + offset < UInt32.size)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source →
            EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              value →
              nextFact (source.write declaration.fvarId value))
      (nextReady :
        CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration next)
  /-- An object field read before a body that is ready at `nextFact`. -/
  | projection {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {index : Nat} {objectId : FVarId}
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {object result : CertiLean.Runtime.Value},
          fact source → source.read objectId = some object →
            CertiLean.Runtime.ObjectProjection index object source source result →
            nextFact (source.write declaration.fvarId result))
      (nextReady :
        CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration next)
  /-- When `resetCalls = true`: `cases x` on a local `x` of type `UInt8`, emitted as an `if`
  (`route`), whose alternatives are ready at the same headroom and fact. -/
  | scalarCases {headroom : Nat} {fact : CertiLean.Runtime.State → Prop} {typeName : Name}
      {resultType : Expr} {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (allowed : resetCalls = true)
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : caseAlternativesUseSwitch alternatives = false)
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives
            directContext returnType caller signatures frame finalHeadroom resetCalls headroom fact
            alternative.getCode) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- A scalar unbox `let y := unbox x` at a type of `ScalarUnbox` (`scalar`), under the boxing
  refinement of the primitives (`boxing`), whose evaluation and the write of `y` give `nextFact`
  from `fact` (`factWrite`), before a body that is ready at `nextFact`. -/
  | unbox {headroom : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {declaration : LetDecl .impure} {next : Code .impure} {valueId : FVarId}
      {surface : Surface.CType} {destinationClightType : Clight.CType}
      (valueShape : declaration.value = .unbox valueId)
      (scalar : ScalarUnbox declaration.type surface destinationClightType)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (factWrite :
        ∀ {source : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source →
            EvalLet (Runtime.model primitives) source declaration.type declaration.value source
              value →
              nextFact (source.write declaration.fvarId value))
      (nextReady :
        CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls headroom fact
        (.let declaration next)
  /-- When `resetCalls = true`: a reset block of `x` whose body, after the field reads `lets` of a
  masked local `h` of the block, which may read scalar fields of `h` (`HolderScalarReads`), is the
  reset block of `h`, whose body runs the `let`s `innerLets` of unboxed scalar literals, boxed
  scalars and constructors before its reuse switch (`innerValue`) on the owned locals
  `letsHeld innerLets (masked' ++ owned')` that they leave, which pass
  `letsReady (reuseLetReady masked')` from `masked' ++ owned'` (`innerReadyLets`) and whose locals
  have the name of no local of `t :: f :: masked`, of the inner token and flag, or of the inner
  field locals and owned locals (`innerLiterals`), and whose
  reuse body runs the steps of `ResetHeldReady` (call `let`s, boxed scalars, releases, `inc`s,
  field projections with their `inc`, scalar literals, scalar and machine-word sets) on the owned
  locals `z' :: restOwned'` of the inner reuse switch, with `z'` known counted, before the reuse
  switch of the block of `x` (`innerSteps`, with the literal premise `literalRefinement`), which
  then runs on the owned locals `held` that the steps leave; entered at the covered fact of
  `x :: owned`, the field positions of `x` and `HolderFields h count` (`entry`), with the premises
  of the two blocks as in
  `JumpStructuralEnvironment.countedCoveredResetHolderLiteralsJoinWith`: ready from
  `headroom + cost + masked'.length + masked.length`, `cost` the cost of the steps, when `body` is
  a chain of stores into `z` (`stores`; the chain is empty or `body` emits no join point,
  `storesJoins`) before a tail that is ready for the covered route from `headroom` at the covered
  fact of `z :: restOwned`. -/
  | resetHolderLiterals {headroom : Nat} {fact : CertiLean.Runtime.State → Prop}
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
      {held : List FVarId} {cost : Nat} {innerLets : List (LetDecl .impure)}
      {reuseTail : Code .impure}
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
      (slowReorder : held.Perm (consumed ++ restOwned))
      (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
      (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
      (storedPositions :
        (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
      (fastReorder :
        (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
      (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
      (value : decl.value = lets.foldr (fun declaration code => .let declaration code)
        (.jp innerDecl innerNext))
      (reads : HolderScalarReads innerSw.origin lets holderPairs [] [] innerSw.released
        innerSw.masked innerIndices)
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
      (innerValue :
        innerDecl.value = innerLets.foldr (fun declaration code => .let declaration code)
          (.jp innerReuseJoin
            (.cases (.mk innerTypeName innerResultType innerFlag.fvarId ⟨innerAlternatives⟩))))
      (innerLiterals : ∀ declaration ∈ innerLets, ((∃ literal, declaration.value = .lit literal ∧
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
      (innerReadyLets :
        letsReady (reuseLetReady innerSw.masked) innerLets (innerSw.masked ++ innerOwned) = true)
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
      (innerSlowReorder :
        (letsHeld innerLets (innerSw.masked ++ innerOwned)).Perm
          (innerConsumed ++ innerRestOwned))
      (innerAllocFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerRsw.alloc.fvarId.name)
      (innerKeptPairs : ∀ pair ∈ innerPairs, pair ∈ innerSw.masked.zip innerIndices)
      (innerStoredPositions :
        (innerRsw.stores.map Prod.fst ++ innerPairs.map Prod.snd).Perm
          (List.range innerSw.size))
      (innerFastReorder :
        (reuseStoredLocals innerRsw.stores ++ (innerPairs.map Prod.fst ++ innerRestOwned)).Perm
          (letsHeld innerLets (innerSw.masked ++ innerOwned)))
      (innerZFresh : ∀ other ∈ innerRestOwned, other.name ≠ innerZ.fvarId.name)
      (reuseFresh : ∀ other ∈ token.fvarId :: flag.fvarId :: sw.masked,
        other.name ≠ innerRsw.alloc.fvarId.name ∧ other.name ≠ innerZ.fvarId.name)
      (ownedAllocFresh : ∀ other ∈ innerOwned, other.name ≠ innerRsw.alloc.fvarId.name)
      (restKept : ∀ id ∈ innerRestOwned, id ∈ innerOwned)
      (innerSteps :
        ResetHeldReady certified program runtime primitives directContext caller signatures
          token.fvarId flag.fvarId sw.masked
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩)))
          [innerZ.fvarId] (innerZ.fvarId :: innerRestOwned) innerReuseJoin.value held cost)
      (literalRefinement : CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (entry :
        ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
          ResetPositions sw.origin sw.released sw.masked indices state ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
          HolderFields innerSw.origin count state)
      (stores : ScalarSetChain z.fvarId reuseTail reuseJoin.value)
      (storesJoins :
        reuseTail = reuseJoin.value ∨ Direct.emitJoinPoints directContext reuseJoin.value = .ok [])
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseTail) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (headroom + cost + innerSw.masked.length + sw.masked.length) fact (.jp decl next)

  /-- When `resetCalls = true`: a reset block of `x` whose body, after the field reads `lets` of a
  masked local `h` of the block, which may read scalar fields of `h` (`HolderScalarReads`), is a
  chain of reset blocks nested at any depth, the first of `h` and each next one of a field local
  of the block around it, whose holders may read scalar fields too, whose innermost block runs
  held steps and whose reuse body is the reuse switch of the block of `x` (`inner`,
  `NestedResetReadyWith … true …` at the token, flag and field locals of the block of `x`), entered
  at the covered fact of `x :: owned`, the field positions of `x`, `HolderFields h count` and the
  fact `innerPre` of the chain (`entry`), which each write of a local named by no local of
  `masked ++ owned` and each count erasure keep: ready from `innerHeadroom + masked.length` when
  `body` is ready for the covered route from `headroom` at the covered fact of `z :: restOwned`. -/
  | resetNestedChain {headroom innerHeadroom : Nat}
      {fact : CertiLean.Runtime.State → Prop} (allowed : resetCalls = true) {fuel : Nat}
      {decl : FunDecl .impure} {next : Code .impure} {sw : Source.Ownership.ResetSwitch}
      {token flag : Param .impure} {owned : List FVarId} {indices : List Nat}
      {reuseJoin : FunDecl .impure} {typeName : Name} {resultType : Expr}
      {alternatives : List (Alt .impure)} {rsw : Source.Ownership.ReuseSwitch} {reuseFuel : Nat}
      {z : Param .impure} {consumed restOwned : List FVarId} {pairs : List (FVarId × Nat)}
      {lets : List (LetDecl .impure)} {innerBlock : Code .impure} {innerOrigin : FVarId}
      {innerReleased holderPairs : List (FVarId × Nat)}
      {innerMasked innerOwned guarded held : List FVarId} {innerIndices : List Nat}
      {count : Nat} {innerPre : CertiLean.Runtime.State → Prop}
      {innerBodyJoins : JoinEnv → JoinEnv}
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
      (value : decl.value = lets.foldr (fun declaration code => .let declaration code) innerBlock)
      (reads :
        HolderScalarReads innerOrigin lets holderPairs [] [] innerReleased innerMasked
          innerIndices)
      (nonempty : lets ≠ [])
      (positions : (holderPairs.map Prod.snd).Perm (List.range count))
      (readsFresh : ∀ declaration ∈ lets,
        ∀ other ∈ token.fvarId :: flag.fvarId :: (sw.masked ++ owned),
          other.name ≠ declaration.fvarId.name)
      (innerPreWrite : ∀ {state : CertiLean.Runtime.State} {localId : FVarId}
          {value : CertiLean.Runtime.Value}, innerPre state →
        (∀ other ∈ sw.masked ++ owned, other.name ≠ localId.name) →
          innerPre (state.write localId value))
      (innerPreErasure : ∀ {state later : CertiLean.Runtime.State}, innerPre state →
        later.CountErasure state → innerPre later)
      (holderReorder : (sw.masked ++ owned).Perm (innerOrigin :: innerOwned))
      (inner :
        NestedResetReadyWith certified program runtime primitives directContext caller true
          innerHeadroom token.fvarId flag.fvarId sw.masked guarded innerOrigin innerReleased
          innerMasked innerIndices innerOwned innerPre innerBlock innerBodyJoins headroom held
          (.jp reuseJoin (.cases (.mk typeName resultType flag.fvarId ⟨alternatives⟩))))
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
      (slowReorder : held.Perm (consumed ++ restOwned))
      (allocFresh : ∀ other ∈ restOwned, other.name ≠ rsw.alloc.fvarId.name)
      (keptPairs : ∀ pair ∈ pairs, pair ∈ sw.masked.zip indices)
      (storedPositions :
        (rsw.stores.map Prod.fst ++ pairs.map Prod.snd).Perm (List.range sw.size))
      (fastReorder :
        (reuseStoredLocals rsw.stores ++ (pairs.map Prod.fst ++ restOwned)).Perm held)
      (zFresh : ∀ other ∈ restOwned, other.name ≠ z.fvarId.name)
      (entry :
        ∀ state, fact state → (CoveredFact frame (sw.origin :: owned) state ∧
          ResetPositions sw.origin sw.released sw.masked indices state ∧
          ObjectLocalsBoxed directContext (sw.masked ++ owned) state) ∧
          HolderFields innerOrigin count state ∧ innerPre state)
      (bodyReady :
        CoveredJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom
          (CoveredFact frame (z.fvarId :: restOwned)) reuseJoin.value) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls
        (innerHeadroom + sw.masked.length) fact (.jp decl next)
  /-- When `resetCalls = true`: a nonpersistent `inc x n check false` with `n ≤ LEAN_RC_INC_MAX`
  (`small`) before a body that is ready at `nextFact`, when every increment by `n` of the value of
  `x` from a state of `fact` with `CountsFit n` reaches a state of `nextFact` (`transport`): ready
  from `headroom + n`. -/
  | increment {headroom count : Nat} {fact nextFact : CertiLean.Runtime.State → Prop}
      {objectId : FVarId} {check : Bool} {next : Code .impure}
      (allowed : resetCalls = true)
      (small : count ≤ 0x10000)
      (transport :
        ∀ {source later : CertiLean.Runtime.State} {value : CertiLean.Runtime.Value},
          fact source → source.read objectId = some value →
            CertiLean.Runtime.Increment value count check false source later →
              CountsFit count source → nextFact later)
      (nextReady :
        CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom resetCalls headroom nextFact next) :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom resetCalls (headroom + count) fact
        (.inc objectId count check false next)

/-- A `CoveredScalarJoinsReady` body is `CoveredScalarJoinsReadyWith` at `resetCalls = false`, with
the same reads and the same body after them, for every program, frame, headroom and fact. -/
theorem CoveredScalarJoinsReady.toWith {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (ready :
      CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom fact code) :
    CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom false headroom fact code := by
  induction ready with
  | joins ready => exact .joins ready
  | scalarProjection valueShape typed aligned fit factWrite _ ih =>
      exact .scalarProjection valueShape typed aligned fit factWrite ih
  | projection valueShape objectType factWrite _ ih =>
      exact .projection valueShape objectType factWrite ih
  | unbox valueShape scalar boxing factWrite _ ih =>
      exact .unbox valueShape scalar boxing factWrite ih

/-- A `CoveredScalarJoinsReadyWith` body at `resetCalls = false` is `CoveredScalarJoinsReady`, with
the same reads and the same body after them, for every program, frame, headroom and fact. -/
theorem CoveredScalarJoinsReady.ofWith {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (ready :
      CoveredScalarJoinsReadyWith certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom false headroom fact code) :
    CoveredScalarJoinsReady certified program runtime projectionIds primitives directContext
      returnType caller signatures frame finalHeadroom headroom fact code := by
  induction ready with
  | joins ready => exact .joins ready
  | scalarProjection valueShape typed aligned fit factWrite _ ih =>
      exact .scalarProjection valueShape typed aligned fit factWrite ih
  | projection valueShape objectType factWrite _ ih =>
      exact .projection valueShape objectType factWrite ih
  | scalarCases allowed => nomatch allowed
  | unbox valueShape scalar boxing factWrite _ ih =>
      exact .unbox valueShape scalar boxing factWrite ih
  | resetHolderLiterals allowed => nomatch allowed
  | resetNestedChain allowed => nomatch allowed
  | increment allowed => nomatch allowed

open CertiLean.EmitC.GeneratedMain in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Soundness of `CoveredScalarJoinsReadyWith`, for all programs.** Under the premises of
`CoveredJoinsReady.countedReturnRecursive` at `resetCalls`, with the laws `ResetCallLaws` of the
calls of `signatures` when `resetCalls = true` (`laws`), and the scalar getters of the header
(`getters`), a `CoveredScalarJoinsReadyWith … resetCalls` body has the counted simulation from
`headroom` to `finalHeadroom` at the fact `fact` under the further entry premise
`ScalarHeapReady`, before every Clight tail `clightTail` that is empty when the body emits no join
point (`tailed`): each scalar field read is
`LocatedEntryRelation.countedScalarProjectionLetRecursiveWith`, each object field read
`LocatedEntryRelation.countedProjectionLetRecursiveWith` and each scalar unbox
`LocatedEntryRelation.countedUnboxLetRecursiveWith` (all at `extra := ScalarHeapReady`, kept by
`ScalarHeapReady.keepsLetAssign`), each `cases` on a byte `LocatedRecursiveWith.scalarIfJoins`
(the dispatch keeps the entry premises), each nonpersistent `inc`
`LocatedEntryRelation.countedIncRecursiveWith` (kept by `ScalarHeapReady.keepsIncrementZero`), and
the body after them is
`CoveredJoinsReady.countedReturnRecursive` at `resetCalls` and `laws`, whose entry premises are
among these (`LocatedRecursiveWith.of_entryPremises_imp`).
-/
theorem CoveredScalarJoinsReadyWith.countedReturnRecursiveWith
    {resetCalls : Bool}
    {ids : DataRuntimeHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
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
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection primitives signatures)
    (laws :
      resetCalls = true →
        ResetCallLaws program runtime ids.release.projection primitives signatures)
    (layer : ObjectTagLayer program runtime)
    (objectTagAbsent : targetLocals layer.ids.objectTag = none)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    (ready :
      CoveredScalarJoinsReadyWith certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom resetCalls headroom
        fact code)
    (bounded : 1 + headroom < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives ids.release.projection
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, ScalarHeapReady]) := by
  induction ready generalizing executionContinuation sourceJoins clightTail with
  | joins ready =>
      have body :=
        CoveredJoinsReady.countedReturnRecursive
          (rootAllocation := rootAllocation)
          (reserved := reserved) (rootMemory := rootMemory) (sourceResult := sourceResult)
          (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          projection_eq certificate composites_eq includes
          decrementRefinement checkedProgramInput directTarget exclusive objectLayout namesNodup
          incrementHeader decrementHeader functionNames compatibility argumentsEnvironment header
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian runs
          laws layer objectTagAbsent structural ready bounded tailed
      unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
      refine LocatedRecursiveWith.of_entryPremises_imp ?_ body
      intro _ _ _ held premise member
      rcases List.mem_cons.mp member with rfl | member
      · exact held _ (List.mem_cons.mpr (.inl rfl))
      rcases List.mem_singleton.mp member with rfl
      exact held _ (List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
  | scalarProjection valueShape typed aligned fit factWrite _ ih =>
      have next :=
        ih bounded (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedScalarProjectionLetRecursiveWith certificate composites_eq
        getters functionNames compatibility valueShape typed aligned fit littleEndian
        (extra := ScalarHeapReady) (fun held => held) ScalarHeapReady.keepsLetAssign factWrite
        next
  | projection valueShape objectType factWrite _ ih =>
      have next :=
        ih bounded (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedProjectionLetRecursiveWith certificate composites_eq
        functionNames compatibility valueShape objectType (extra := ScalarHeapReady) factWrite
        (fun _ outcome preservation held =>
          ScalarHeapReady.keepsLetAssign outcome.initialRelation.runtime
            outcome.finalRelation.runtime rfl outcome.allocationExtension preservation
            outcome.destinationLookup outcome.assignment held)
        next
  | scalarCases _ discriminantType route _ ih =>
      exact LocatedRecursiveWith.scalarIfJoins compatibility discriminantType route
        (by
          intro alternative member _ _ _ _ lowering
          have arm :=
            ih alternative member bounded
              (executionContinuation :=
                ClightSemantics.Continuation.afterSourceSeq clightTail executionContinuation)
              (sourceJoins := sourceJoins) (clightTail := lowering.clightJoins)
              (tailed := lowering.clightJoins_eq_nil)
          rw [ClightSemantics.Continuation.callContinuation_afterSourceSeq] at arm
          exact arm)
  | unbox valueShape scalar boxing factWrite _ ih =>
      have next :=
        ih bounded (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      rw [projection_eq] at next ⊢
      exact LocatedEntryRelation.countedUnboxLetRecursiveWith certificate functionNames boxing
        scalar valueShape rfl (extra := ScalarHeapReady) factWrite
        (fun _ outcome preservation held =>
          ScalarHeapReady.keepsLetAssign outcome.initialRelation.runtime
            outcome.finalRelation.runtime rfl outcome.allocationExtension preservation
            outcome.destinationLookup outcome.assignment held)
        next
  | @resetHolderLiterals headroom fact allowed fuel decl next sw token flag owned indices reuseJoin
      typeName resultType alternatives rsw reuseFuel z consumed restOwned pairs innerFuel innerDecl
      innerNext innerSw innerToken innerFlag innerOwned innerIndices innerReuseJoin innerTypeName
      innerResultType innerAlternatives innerRsw innerReuseFuel innerZ innerConsumed innerRestOwned
      innerPairs lets holderPairs count held cost innerLets reuseTail switch params typed
      declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct
      reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs consumedTypes
      slowReorder allocFresh keptPairs storedPositions fastReorder zFresh value reads nonempty
      positions readsFresh holderReorder innerSwitch innerParams innerTyped innerDeclarationType
      innerDiscriminantType innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh
      innerFlagFresh innerDistinct outerFresh innerValue innerLiterals innerReadyLets
      innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType innerReference innerFits
      innerConsumedArgs
      innerConsumedTypes innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions
      innerFastReorder innerZFresh reuseFresh ownedAllocFresh restKept innerSteps literalRefinement
      entry stores storesJoins bodyReady =>
      obtain ⟨basePrimitives, baseRuns, images, around⟩ := laws allowed
      have block :=
        JumpStructuralEnvironment.countedCoveredResetHolderLiteralsJoinWith
          (certified := certified)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
          (headroom := headroom + cost) (frame := frame) (indices := indices) (count := count)
          (readyLets := innerReadyLets) (extra := ScalarHeapReady) (resultRelation :=
            FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime primitives ids.release.projection
                executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
          projection_eq certificate composites_eq includes decrementRefinement
          checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
          decrementHeader functionNames compatibility argumentsEnvironment header
          constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
          structural switch params typed declarationType discriminantType releasedFresh
          checkReleased checkFresh tokenFresh flagFresh distinct (by omega) value holderReorder
          innerSwitch innerParams innerTyped innerDeclarationType innerDiscriminantType
          innerReleasedFresh innerCheckReleased innerCheckFresh innerTokenFresh innerFlagFresh
          innerDistinct outerFresh innerValue (fun _ => literalRefinement) innerLiterals
          innerReuseSwitch innerReuseTarget innerReuseParams innerFlagType
          innerReference innerFits
          innerConsumedArgs innerConsumedTypes
          innerSlowReorder innerAllocFresh innerKeptPairs innerStoredPositions innerFastReorder
          innerZFresh reuseFresh ownedAllocFresh restKept ScalarHeapReady.keepsLetAssign
          ScalarHeapReady.keepsJump ScalarHeapReady.keepsIncrementZero
          ScalarHeapReady.keepsDecrement ScalarHeapReady.keepsRelease
          ScalarHeapReady.keepsPreserveTarget
          (fun {_} {_} next => by
            rw [projection_eq] at next ⊢
            exact LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith reads nonempty
              positions certificate composites_eq (fun _ => getters) functionNames compatibility
              littleEndian (fun _ {_ _ _} held => held) ScalarHeapReady.keepsLetAssign
              (fun declaration member {_} {_} holds => holds.writeFresh
                (fun other inside => readsFresh declaration member other
                  (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)))
                (fun other inside => readsFresh declaration member other
                  (List.mem_cons_of_mem _
                    (List.mem_cons_of_mem _ (List.mem_append_left _ inside))))
                (readsFresh declaration member _ List.mem_cons_self)
                (readsFresh declaration member _ (List.mem_cons_of_mem _ List.mem_cons_self)))
              next)
          (by
            intro bodyContinuation bodyCall _ _ _ _ bodyLowering valid avoids below unreserved
              _ _ _ _ _ located counts holds
            exact LocatedEntryRelation.countedResetHeldCountedRecursive (indices := indices)
              (size := sw.size) baseRuns images around argumentsEnvironment header
              literalRefinement includes decrementRefinement checkedProgramInput decrementHeader
              functionNames projection_eq incrementHeader directTarget certificate composites_eq
              compatibility setterIncludes setters littleEndian constructorIncludes objectSetHeader
              innerSteps (by omega)
              (LocatedEntryRelation.countedHeldReuseJoinCountedRecursive constructorIncludes
                setterIncludes argumentsEnvironment objectSetHeader tagHeader setters littleEndian
                compatibility header structural reuseSwitch reuseTarget reuseParams flagType
                reference (by omega) fits consumedArgs consumedTypes slowReorder allocFresh
                keptPairs storedPositions fastReorder zFresh
                (fun {reuseContinuation} same => by
                  intro _ _ _ _ reuseLowering
                  refine ScalarSetChain.coveredCountedRecursive setterIncludes argumentsEnvironment
                    setters littleEndian stores storesJoins (fun tailTailed => ?_)
                    reuseLowering.lowering.clightJoins_eq_nil
                  have body :=
                    CoveredJoinsReady.countedReturnRecursive
                      (rootAllocation := rootAllocation)
                      (reserved := reserved) (rootMemory := rootMemory)
                      (sourceResult := sourceResult)
                      (executionContinuation := reuseContinuation)
                      (sourceJoins :=
                        (((sourceJoins.insert decl).insert innerDecl).insert
                          innerReuseJoin).insert reuseJoin)
                      projection_eq certificate composites_eq includes
                      decrementRefinement checkedProgramInput directTarget exclusive objectLayout
                      namesNodup incrementHeader decrementHeader functionNames compatibility
                      argumentsEnvironment header constructorIncludes setterIncludes
                      objectSetHeader tagHeader setters littleEndian runs laws layer
                      objectTagAbsent structural bodyReady (by omega) (clightTail := _) tailTailed
                  unfold CountedReturnRecursive at body
                  rw [same.trans bodyCall] at body
                  exact body))
              valid avoids below unreserved located counts
              ⟨holds.1, fun _ member => by rw [List.mem_singleton.mp member]; exact holds.2⟩)
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        scalarHeld
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts (entry _ held)
        scalarHeld
  | @resetNestedChain headroom innerHeadroom fact allowed fuel decl next sw token flag owned
      indices reuseJoin typeName resultType alternatives rsw reuseFuel z consumed restOwned pairs
      lets innerBlock innerOrigin innerReleased holderPairs innerMasked innerOwned guarded
      heldLocals innerIndices count innerPre innerBodyJoins switch params typed declarationType
      discriminantType releasedFresh checkReleased checkFresh tokenFresh flagFresh distinct value
      reads nonempty positions readsFresh innerPreWrite innerPreErasure holderReorder inner
      literalRefinement reuseSwitch reuseTarget reuseParams flagType reference fits consumedArgs
      consumedTypes slowReorder allocFresh keptPairs storedPositions fastReorder zFresh entry
      bodyReady =>
      have headroomBelow := inner.bodyHeadroom_le
      have block :=
        JumpStructuralEnvironment.countedCoveredResetHolderNestedJoinWith
          (extra := ScalarHeapReady) (bodyExtra := fun _ _ _ => True)
          (certified := certified) (frame := frame) (indices := indices)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) (clightTail := clightTail)
          (innerHeadroom := innerHeadroom) (resultRelation :=
            FramedResultRelation reserved rootMemory returnType
              (CountedResultRelation program runtime primitives ids.release.projection
                executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
          (pre := fun state => HolderFields innerOrigin count state ∧ innerPre state)
          (preGuarded := sw.masked ++ owned)
          projection_eq certificate composites_eq includes decrementRefinement
          checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
          decrementHeader functionNames compatibility argumentsEnvironment header structural
          switch params typed declarationType discriminantType releasedFresh checkReleased
          checkFresh tokenFresh flagFresh distinct value holderReorder (fun _ member => member)
          (fun holds fresh =>
            ⟨holds.1.write (fresh _ (holderReorder.mem_iff.mpr List.mem_cons_self)),
              innerPreWrite holds.2 fresh⟩)
          (fun holds erasure => ⟨holds.1.of_countErasure erasure, innerPreErasure holds.2 erasure⟩)
          ScalarHeapReady.keepsLetAssign ScalarHeapReady.keepsJump
          ScalarHeapReady.keepsIncrementZero ScalarHeapReady.keepsDecrement
          ScalarHeapReady.keepsRelease ScalarHeapReady.keepsPreserveTarget
          (fun {_} {_} next => by
            rw [projection_eq] at next ⊢
            refine LocatedRecursiveWith.of_entryPremises_imp ?_
              (LocatedEntryRelation.countedHolderFieldsScalarReadsRecursiveWith reads nonempty
                positions certificate composites_eq (fun _ => getters) functionNames compatibility
                littleEndian (fun _ {_ _ _} held => held) ScalarHeapReady.keepsLetAssign
                (headroom := innerHeadroom)
                (fact := fun state => ResetReuseEntryHeldCells directContext frame
                  (sw.masked ++ owned) sw.masked indices sw.size token.fvarId flag.fvarId [] state ∧
                  innerPre state)
                (fun declaration member {_} {_} holds =>
                  ⟨holds.1.writeFresh
                    (fun other inside => readsFresh declaration member other
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside)))
                    (fun other inside => readsFresh declaration member other
                      (List.mem_cons_of_mem _
                        (List.mem_cons_of_mem _ (List.mem_append_left _ inside))))
                    (readsFresh declaration member _ List.mem_cons_self)
                    (readsFresh declaration member _ (List.mem_cons_of_mem _ List.mem_cons_self)),
                    innerPreWrite holds.2 fun other inside => readsFresh declaration member other
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inside))⟩)
                (LocatedRecursiveWith.of_entryPremises_imp ?_ next))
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
          (fun {_ _} => NestedResetReadyWith.simulation
            projection_eq certificate composites_eq includes decrementRefinement
            checkedProgramInput directTarget exclusive objectLayout namesNodup incrementHeader
            decrementHeader functionNames compatibility argumentsEnvironment header structural
            constructorIncludes setterIncludes objectSetHeader tagHeader setters littleEndian
            literalRefinement (extra := ScalarHeapReady) (bodyExtra := fun _ _ _ => True)
            ScalarHeapReady.keepsLetAssign ScalarHeapReady.keepsJump
            ScalarHeapReady.keepsIncrementZero ScalarHeapReady.keepsDecrement
            ScalarHeapReady.keepsRelease ScalarHeapReady.keepsPreserveTarget
            (fun _ _ _ _ => trivial)
            (by unfold KeepsLetAssign; intros; trivial) (by unfold KeepsJump; intros; trivial)
            (by unfold KeepsIncrementZero; intros; trivial)
            (by unfold KeepsDecrement; intros; trivial) (by unfold KeepsRelease; intros; trivial)
            (by unfold KeepsPreserveTarget; intros; trivial)
            (by unfold KeepsScalarStoreExtend; intros; trivial) (by intros; trivial)
            (by intros; trivial) (by intros; trivial) (by intros; trivial)
            (fun _ => getters) (fun _ {_ _ _} held => held) inner (by omega)
            (sourceJoins := sourceJoins.insert decl) (frame := frame) (cells := [])
            (fun _ member => absurd member List.not_mem_nil) (keep := fun _ => True)
            (fun _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial))
          (by
            intro bodyContinuation bodyCall _ _ _ _ bodyLowering
            refine LocatedRecursiveWith.withTrue_iff.mpr ?_
            exact LocatedEntryRelation.countedHeldReuseJoinCountedRecursive constructorIncludes
              setterIncludes argumentsEnvironment objectSetHeader tagHeader setters
              littleEndian compatibility header structural reuseSwitch reuseTarget reuseParams
              flagType reference (by omega) fits consumedArgs consumedTypes slowReorder
              allocFresh keptPairs storedPositions fastReorder zFresh
              (fun {reuseContinuation} same => by
                intro _ _ _ _ reuseLowering
                have body :=
                  CoveredJoinsReady.countedReturnRecursive
                    (rootAllocation := rootAllocation)
                    (reserved := reserved) (rootMemory := rootMemory)
                    (sourceResult := sourceResult)
                    (executionContinuation := reuseContinuation)
                    (sourceJoins := (innerBodyJoins (sourceJoins.insert decl)).insert reuseJoin)
                    projection_eq certificate composites_eq includes
                    decrementRefinement checkedProgramInput directTarget exclusive objectLayout
                    namesNodup incrementHeader decrementHeader functionNames compatibility
                    argumentsEnvironment header constructorIncludes setterIncludes
                    objectSetHeader tagHeader setters littleEndian runs laws layer
                    objectTagAbsent structural bodyReady (by omega)
                    (clightTail := reuseLowering.lowering.clightJoins)
                    reuseLowering.lowering.clightJoins_eq_nil
                unfold CountedReturnRecursive CountedLocatedRecursiveWith at body
                rw [same.trans bodyCall] at body
                intro valid avoids below unreserved _ _ _ _ _ located counts holds
                exact body valid avoids below unreserved located counts holds.1))
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        scalarHeld
      exact block reservedValid rootAvoids rootBelow localsUnreserved located counts (entry _ held)
        scalarHeld
  | increment _ small transport _ ih =>
      have next :=
        ih (by omega) (executionContinuation := executionContinuation) (sourceJoins := sourceJoins)
          (clightTail := clightTail)
          (tailed := fun joins => tailed (by simpa only [Direct.emitJoinPoints] using joins))
      exact LocatedEntryRelation.countedIncRecursiveWith includes checkedProgramInput
        incrementHeader directTarget functionNames small transport
        ScalarHeapReady.keepsIncrementZero next

open CertiLean.EmitC.GeneratedMain in
open CertiLean.CompCert.V318.Concrete.Laws in
/--
**Soundness of `CoveredScalarJoinsReady`, for all programs.** Under the premises of
`CoveredJoinsReady.countedReturnRecursive` and the scalar getters of the header (`getters`), a
`CoveredScalarJoinsReady` body has the counted simulation from `headroom` to `finalHeadroom` at the
fact `fact` under the further entry premise `ScalarHeapReady`, before every Clight tail
`clightTail` that is empty when the body emits no join point (`tailed`):
`CoveredScalarJoinsReadyWith.countedReturnRecursiveWith` at `resetCalls = false` (no laws are
needed) of `CoveredScalarJoinsReady.toWith`.
-/
theorem CoveredScalarJoinsReady.countedReturnRecursiveWith
    {ids : DataRuntimeHeaderClight.Identifiers} {functionDeclaration : Decl .impure}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {returnType : Expr} {finalHeadroom headroom : Nat} {frame : List CertiLean.Runtime.Value}
    {fact : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (projection_eq :
      ids.release.projection = Program.GeneratedMainInlineHeader.identifiers.projection)
    (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
    (composites_eq : program.composites = GeneratedMain.Clight1Execution.Layout.composites)
    (getters : GetterMembers program)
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
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime ids.release.projection primitives signatures)
    (layer : ObjectTagLayer program runtime)
    (objectTagAbsent : targetLocals layer.ids.objectTag = none)
    {root : Option LexicalRoot}
    (structural :
      JumpStructuralEnvironment program runtime ids.release.projection
        directContext lowered functionContinuation root)
    (ready :
      CoveredScalarJoinsReady certified program runtime ids.release.projection primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom fact code)
    (bounded : 1 + headroom < 2 ^ 31)
    {executionContinuation : ClightSemantics.Continuation (clightModel program runtime)}
    {sourceJoins : JoinEnv} {clightTail : List Clight.Statement}
    (tailed : Direct.emitJoinPoints directContext code = .ok [] → clightTail = []) :
    LocatedRecursiveWith (some ⟨reserved, rootMemory, default⟩) none program runtime primitives
      ids.release.projection directContext lowered functionContinuation executionContinuation
      targetLocals rootAllocation sourceJoins sourceResult
      (FramedResultRelation reserved rootMemory returnType
        (CountedResultRelation program runtime primitives ids.release.projection
          executionContinuation.callContinuation targetLocals rootAllocation finalHeadroom))
      code clightTail root
      (entryPremises :=
        [CountsReady headroom, fun _ sourceState _ => fact sourceState, ScalarHeapReady]) :=
  CoveredScalarJoinsReadyWith.countedReturnRecursiveWith (resetCalls := false) projection_eq
    certificate composites_eq getters includes decrementRefinement checkedProgramInput directTarget
    exclusive objectLayout namesNodup incrementHeader decrementHeader functionNames compatibility
    argumentsEnvironment header constructorIncludes setterIncludes objectSetHeader tagHeader setters
    littleEndian runs (fun no => nomatch no) layer objectTagAbsent structural ready.toWith bounded
    tailed

end CertiLean.CompCert.V318.Concrete.Runtime
