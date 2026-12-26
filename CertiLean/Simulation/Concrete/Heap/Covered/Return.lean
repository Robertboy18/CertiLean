/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLean.Simulation.Concrete.Heap.Covered.Constructor

/-!
# Runs of covered bodies

`CoveredRunReady` is the readiness of a covered body, and `CoveredRunReady.countedReturnRecursive` and
`CoveredRunReady.returns` run it to its return. `Heap/Covered/Run.lean` closes the calls of a module.
-/

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation
open CertiLean.Simulation.Concrete.Heap

variable {moduleName : Name} {declarationNames : Array Name} {output : String}
    {resolved : Resolve.FunctionSection} {runtimeBoundary : Resolve.RuntimeBoundary}
    {runtimeHeader : Program.HeaderBoundary} {main : Clight.Ident}
    {certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main}
    {program : CheckedProgram} {runtime : Runtime.Interface} {primitives : Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers} {directContext : Direct.Context}
    {lowered : ToClight.LoweredFunction}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation} {reserved : Block → Prop} {rootMemory : Memory.State}
    {sourceJoins : JoinEnv} {sourceResult : ExecResult (Runtime.model primitives)}
    {resultRelation :
      ExecResult (Runtime.model primitives) →
        ClightSemantics.State (clightModel program runtime) → Prop}

/--
`CoveredRunReady … returnType caller signatures frame finalHeadroom headroom owned code`: a body
whose nonpersistent `inc` and `dec` run at every count, at the covered fact for the owned locals
`owned` and the frame `frame`, with calls of the counted declarations `signatures` in the generated
function `caller`: `return` of an owned local, a projection `let` of a borrowed result, a
nonpersistent `inc` (the local gains owned copies), a nonpersistent `dec x 1 check false none` of
an owned local (at any position, `reorder`), and `dec x 1 check false (some n)` with `n < 2 ^ 32`,
the persistent `inc` and `dec`, a call `let`,
the `let` of a scalar literal, of a `UInt8`, `UInt16` or `UInt32` unbox or of a value that lowers
to `lean_box(index)`,
whose local is owned and holds no reference, a `cases` on a `uint8_t` local whose alternatives
are covered on the same owned locals, the `let` of a `Nat` literal below `UInt32.size` with an
object type, whose local is owned and holds a tagged scalar, a constructor `let` with a runtime
field on owned locals of object type, followed by the scalar stores `sset` and machine-word
stores `uset` into the new object by the setters of the runtime header.
-/
inductive CoveredRunReady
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
    Nat → List FVarId → Code .impure → Prop where
  /-- `return x` of an owned local `x` with the representation of `returnType`: the caller
  receives the reference that `x` owns. -/
  | «return» {headroom : Nat} {owned : List FVarId}
      (fvarId : FVarId)
      (ready : ReturnTypeReadiness.ReturnReady directContext returnType fvarId)
      (le : finalHeadroom ≤ headroom)
      (owned_mem : fvarId ∈ owned) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.return fvarId)
  /-- `let y := x.i; next` (`oproj`) with an object result type, where no owned local has the
  name of `y`. -/
  | projection {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {objectId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (composites_eq :
        program.composites = GeneratedMain.Clight1Execution.Layout.composites)
      (valueShape : declaration.value = .oproj index objectId)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.let declaration next)
  /-- `inc x n c false; next` with `n ≤ LEAN_RC_INC_MAX`: `x` gains `n` owned copies. -/
  | inc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (header :
        OwnershipHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (small : count ≤ 0x10000)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom
            headroom (List.replicate count objectId ++ owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom (headroom + count) owned
        (.inc objectId count check false next)
  /-- `dec x 1 c false none; next` (`lean_dec` or `lean_dec_ref`) of an owned local `x`, at every
  count. -/
  | decCall {headroom : Nat} {owned kept : List FVarId} {objectId : FVarId} {check : Bool}
      {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (reorder : owned.Perm (objectId :: kept))
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom kept next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.dec objectId 1 check false none next)
  /-- A persistent `inc`, which keeps the state. -/
  | persistentInc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.inc objectId count check true next)
  /-- A persistent `dec`, which keeps the state. -/
  | persistentDec {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {objects : Option Nat} {next : Code .impure}
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom owned next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom headroom owned
        (.dec objectId count check true objects next)

  /-- A call `let y := f ids` of a counted declaration `f` of `signatures` on variables `ids`
  that are owned locals, whose owned positions are the locals `consumed`; after the call the
  owned locals are `y` and the others, `kept`. When `f` has no object result, `y` has no object
  type. -/
  | call {headroom : Nat} {owned consumed kept : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {signature : CountedSignature certified program runtime}
      {ids : List FVarId}
      (callLet :
        CallLet program directContext caller (CountedSignature.functions signatures) declaration)
      (notTail : Direct.isTailCall directContext (.let declaration next) = false)
      (signature_eq : signatures callLet.name = some signature)
      (arguments_eq : callLet.arguments.toList = ids.map fun id => (.fvar id : Arg .impure))
      (parameterTypes :
        CallParameterTypes directContext callLet.arguments.toList
          signature.callee.declaration.params.toList)
      (resultTyped :
        ∀ result, GeneratedValueType result signature.callee.declaration.type →
          GeneratedValueType result declaration.type)
      (consumed_eq :
        CertiLean.Runtime.ownedArguments
            (signature.callee.declaration.params.toList.map (·.borrow)) ids = consumed)
      (ownedIds : ∀ id ∈ ids, id ∈ owned)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (resultBoxed :
        Direct.isObjectType signature.callee.declaration.type = false →
          ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: kept) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom (headroom + signature.cost) owned
        (.let declaration next)
  /-- `let x := l; next` of an unboxed scalar literal `l` (`uint8` to `usize`), when the literal
  step of the primitives is the concrete relation, where no owned local has the name of `x` and
  `x` has no object type: `x` is an owned local of `next`, and its value owns no reference. -/
  | scalarLiteral {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : LitValue} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit literal)
      (scalarLiteral : LiteralLowering.IsScalarLiteral literal)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (localScalar : ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `let y : UInt32 := unbox x; next`, when the unbox of the primitives is the concrete
  relation, where no owned local has the name of `y` and `y` has no object type: `y` is an owned
  local of `next`, and its value, a scalar, owns no reference. -/
  | unbox {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {valueId : FVarId}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (declarationType : declaration.type = ImpureType.uint32)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (localScalar : ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `cases x` on a `uint8_t` local `x` that the emitter lowers to a C `if`, whose alternatives
  emit no join points and are covered on the same owned locals at the same headroom. -/
  | scalarIf {headroom : Nat} {owned : List FVarId} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)}
      (discriminantType : directContext.localType discriminant = some ImpureType.uint8)
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = false)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredRunReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom headroom owned alternative.getCode) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `cases x` on a `uint8_t` local `x` that takes the general switch route, whose alternatives
  emit no join points and are covered on the same owned locals at the same headroom. -/
  | scalarSwitch {headroom : Nat} {owned : List FVarId} {typeName : Name} {resultType : Expr}
      {discriminant : FVarId} {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (route : SemanticBridge.caseAlternativesUseSwitch alternatives = true)
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (uint8 : Direct.ofImpureType? discriminantType = some .uint8)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          CoveredRunReady certified program runtime projectionIds primitives directContext
            returnType caller signatures frame finalHeadroom headroom owned alternative.getCode) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))
  /-- `dec x 1 c false (some n); next` (`lean_dec_ref_known`) with `n < 2 ^ 32` of an owned local
  `x`, at every count. -/
  | decKnownCall {headroom : Nat} {owned kept : List FVarId} {objectId : FVarId} {check : Bool}
      {objects : Nat} {next : Code .impure}
      (includes : RefCountRuntimeLayer.Includes runtime)
      (decrementRefinement : CertiLean.Runtime.DecrementRefinement primitives)
      (header :
        OwnershipDecrementHeaderClight.HeaderBoundaryCertificate LP64ClightContext.context
          runtimeHeader)
      (fit : objects < 2 ^ 32)
      (reorder : owned.Perm (objectId :: kept))
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives
          directContext returnType caller signatures frame finalHeadroom headroom kept next) :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType caller signatures frame finalHeadroom
          headroom owned (.dec objectId 1 check false (some objects) next)
  /-- `let y := v; next` of a value `v` that lowers to `lean_box(index)` with `index < 2 ^ 31`
  (`Clight1.BoxedScalarValue`: `◾` or a constructor without runtime fields) at an object type,
  where no owned local has the name of `y`: `y` is an owned local of `next`, `copies + 1` times, and
  its value, the boxed scalar `index`, owns no reference (`OwnedLocalsCovered.share`). -/
  | boxedScalar {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {index : Nat} {functionDeclaration : Decl .impure} {copies : Nat}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (boxHeader :
        Clight1.BoxHeader.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : Clight1.BoxedScalarValue index declaration.value)
      (fit : index < 2 ^ 31)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (List.replicate copies declaration.fvarId ++ declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `let x := n; next` of a `Nat` literal `n` below `UInt32.size` with an object type (the C
  code calls `lean_unsigned_to_nat`), when the literal step of the primitives is the concrete
  relation, where no owned local has the name of `x`: `x` is an owned local of `next`, and its
  value, a tagged scalar, owns no reference. -/
  | natural {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {literal : Nat} {functionDeclaration : Decl .impure}
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (literalHeader :
        Clight1.LiteralRuntimeHeader.BoundaryCertificate LP64ClightContext.context runtimeHeader)
      (literalRefinement :
        CertiLean.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
      (valueShape : declaration.value = .lit (.nat literal))
      (range : literal < UInt32.size)
      (objectType : Direct.isObjectType declaration.type = true)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `let y := ctor info xs; next` of a constructor with a runtime field, whose arguments `xs`
  are the owned locals `consumed` of object type, where no other owned local (`kept`) has the
  name of `y`: the values of `consumed` move into the new object, and `y`, which owns it, replaces
  them among the owned locals. The front chain of stores `sset` and `uset` into the new object by
  the setters of the runtime header (`setters`) follows, and `next` past it
  (`ScalarSetChain.strip`) is covered: the stores keep the locals, the header and the children of
  the object, and act on the new object, which is counted. -/
  | reference {headroom : Nat} {owned consumed kept : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {info : CtorInfo} {arguments : Array (Arg .impure)}
      {functionDeclaration : Decl .impure}
      (includes : ConstructorRuntimeLayer.Includes runtime program projectionIds)
      (directContext_eq :
        directContext = {
          resolved.context runtimeBoundary with
          currentFunction := functionDeclaration.name
          currentParameters := functionDeclaration.params
        })
      (setterHeader :
        Clight1.ObjectSet.HeaderBoundaryCertificate LP64ClightContext.context runtimeHeader)
      (valueShape : declaration.value = .ctor info arguments)
      (arguments_eq : arguments.toList = consumed.map fun id => (.fvar id : Arg .impure))
      (reference : ¬(info.size = 0 && info.usize = 0 && info.ssize = 0))
      (objectTypes :
        ∀ id ∈ consumed, ∃ type, directContext.localType id = some type ∧
          Direct.isObjectType type = true)
      (reorder : owned.Perm (consumed ++ kept))
      (fresh : ∀ other ∈ kept, other.name ≠ declaration.fvarId.name)
      (setterIncludes : ScalarSetRuntimeLayer.Includes runtime program)
      (setters : ScalarSetters program runtimeHeader)
      (littleEndian : primitives.byteOrder = .little)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: kept) (ScalarSetChain.strip declaration.fvarId next)) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)
  /-- `let y : UInt8 := unbox x; next` or the same at `UInt16` (`NarrowUnbox`), when the unbox of
  the primitives is the concrete relation, where no owned local has the name of `y` and `y` has no
  object type: `y` is an owned local of `next`, and its value, a scalar, owns no reference. -/
  | unboxNarrow {headroom : Nat} {owned : List FVarId} {declaration : LetDecl .impure}
      {next : Code .impure} {valueId : FVarId} {surface : Surface.CType} {size : Clight.IntSize}
      (projectionIds_eq :
        projectionIds = Program.GeneratedMainInlineHeader.identifiers.projection)
      (certificate : GeneratedMain.Clight1Execution.EmittedProgram.Certificate program)
      (boxing : CertiLean.Runtime.BoxingRefinement primitives)
      (valueShape : declaration.value = .unbox valueId)
      (narrow : NarrowUnbox declaration.type surface size)
      (fresh : ∀ other ∈ owned, other.name ≠ declaration.fvarId.name)
      (localScalar : ScalarLocal directContext declaration.fvarId)
      (nextReady :
        CoveredRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom headroom
          (declaration.fvarId :: owned) next) :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned (.let declaration next)

/-- Soundness of `CoveredRunReady` from caller worlds with a premise: a counted simulation from
`headroom` to `finalHeadroom` at the covered fact (`CountedReturnRecursive`), for every program of
`certified`, when the calls of the names of `signatures` are `CoveredCallRunsAbove above` (`runs`),
`above` holds at every world and memory reached from the root with the locals added to the
reserved blocks (`aboveAt`) and the count 1 has room for `headroom` (`bounded`), by the node rules
`coveredDecCallRecursive`, `coveredDecKnownCallRecursive`, `coveredIncRecursive`,
`coveredProjectionLetRecursive`, `coveredCallLetRecursiveAbove`,
`countedConstructorLetStripRecursive` (whose transport is `CoveredFact.constructorLet`, and whose
stores keep the covered fact, `CoveredFact.scalarSet` and `CoveredFact.usizeSet`). -/
theorem CoveredRunReady.countedReturnRecursiveAbove
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRunsAbove above program runtime projectionIds primitives signatures)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CoveredFact frame owned)
      code root := by
  induction ready generalizing executionContinuation with
  | «return» fvarId ready le _ =>
      exact LocatedEntryRelation.countedReturnRecursive fvarId ready le
  | projection projectionIds_eq certificate composites_eq valueShape objectType fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredProjectionLetRecursive certificate composites_eq
        functionNames compatibility valueShape objectType fresh (nextRecursive bounded)
  | inc includes header small _ nextRecursive =>
      exact LocatedEntryRelation.coveredIncRecursive (certified := certified) includes
        checkedProgramInput header directTarget functionNames small (nextRecursive (by omega))
  | decCall includes decrementRefinement header reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecCallRecursive (certified := certified) includes
        decrementRefinement checkedProgramInput header functionNames reorder
        (nextRecursive bounded)
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive (nextRecursive bounded)
  | persistentDec decrementRefinement _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentDecRecursive decrementRefinement
        (nextRecursive bounded)
  | @call headroom owned consumed kept declaration next signature ids callLet notTail
      signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh _ _
      nextRecursive =>
      have function_eq : callLet.function = signature.callee.lowered.function := by
        have lookup := callLet.functionLookup
        simp only [CountedSignature.functions, signature_eq, Option.map_some] at lookup
        exact (Option.some.inj lookup).symm
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      have arguments :
          ∀ {sourceState : CertiLean.Runtime.State} {values : List CertiLean.Runtime.Value},
            CoveredFact frame owned sourceState →
            EvalArgs (Runtime.model primitives) sourceState callLet.arguments.toList values →
            CertiLean.Runtime.ownedArguments
                (signature.callee.declaration.params.toList.map (·.borrow)) values =
                consumed.filterMap sourceState.read ∧
              ∀ address, CertiLean.Runtime.Value.heap address ∈ values →
                (sourceState.heap address).isSome := by
        intro sourceState values holds evaluation
        rw [arguments_eq] at evaluation
        exact coveredArguments consumed_eq (fun id member => .inl (ownedIds id member)) holds
          evaluation
      exact LocatedEntryRelation.coveredCallLetRecursiveAbove callLet notTail
        (AllocationRemainingFVarReads.callArgumentsSetups_of_variables callLet.argumentTypes
          (by
            intro argument member erased
            rw [arguments_eq] at member
            obtain ⟨id, _, rfl⟩ := List.mem_map.mp member
            cases erased))
        aboveAt
        (fun {sourceState evaluatedState values result} holds sourceTyped evaluation called => by
          obtain ⟨ownedValues, allocated⟩ := arguments holds evaluation
          have entry :
              CertiLean.Source.Ownership.Invariant.Entry
                ((consumed ++ kept).filterMap sourceState.read ++ frame) sourceState
                sourceState :=
            holds.1.perm reorder
          rw [List.filterMap_append, List.append_assoc, ← ownedValues] at entry
          obtain ⟨reads, run⟩ :=
            runs.run signature_eq
              (CallParameterTypes.parametersTyped sourceTyped parameterTypes evaluation) entry
              holds.2 allocated called
          rw [function_eq]
          exact ⟨reads, (run _ bounded).mono (resultTyped _) (Nat.le_refl _) (Nat.le_refl _)⟩)
        runs.contract flags_eq (Nat.le_add_left _ _) reorder arguments
        (fun {sourceState values} _ sourceTyped evaluation => by
          rw [signatureObjects_of_eq signature_eq]
          refine CallParameterTypes.objectArgumentsBoxed
            (sourceTyped.objectLocalsBoxed (owned := ids)) parameterTypes ?_ evaluation
          intro id member
          rw [arguments_eq] at member
          obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
          cases same
          exact otherMember)
        fresh bounded (nextRecursive (by omega))
  | scalarLiteral directContext_eq literalRefinement valueShape scalarLiteral fresh _ _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedScalarLiteralLetRecursive (certified := certified)
          ⟨directContext_eq⟩ literalRefinement valueShape scalarLiteral
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
            exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | unbox projectionIds_eq certificate boxing valueShape declarationType fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate functionNames boxing
          .uint32 valueShape declarationType
          (fun holds evaluation =>
            ⟨holds.1.writeOwned fresh
                (unboxLet_unheaped boxing valueShape evaluation).2,
              holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | scalarIf discriminantType route joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarIfRecursive compatibility discriminantType route
          joinPoints (fun alternative member => armsRecursive alternative member bounded)
          fun _ _ _ _ holds _ _ => holds
  | scalarSwitch route discriminantLookup uint8 joinPoints _ armsRecursive =>
      exact
        LocatedEntryRelation.countedScalarSwitchRecursive route discriminantLookup uint8
          joinPoints
          (fun alternative member armContinuation armReturn => by
            have arm :=
              armsRecursive alternative member bounded (executionContinuation := armContinuation)
            unfold CountedReturnRecursive at arm
            rw [armReturn] at arm
            exact arm)
  | decKnownCall includes decrementRefinement header fit reorder _ nextRecursive =>
      exact LocatedEntryRelation.coveredDecKnownCallRecursive (certified := certified) includes
        decrementRefinement checkedProgramInput header directTarget functionNames fit reorder
        (nextRecursive bounded)
  | boxedScalar directContext_eq boxHeader literalRefinement valueShape fit objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedBoxedScalarLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ boxHeader literalRefinement
          valueShape fit objectType
          (fun holds evaluation => by
            obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
            exact ⟨holds.1.writeOwnedShared fresh (by nofun) _, holds.2.1.write _ _,
              holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | natural directContext_eq literalHeader literalRefinement valueShape range objectType fresh _
      nextRecursive =>
      exact
        LocatedEntryRelation.countedNaturalLetRecursive (certified := certified)
          ⟨checkedProgramInput, directContext_eq, functionNames⟩ literalHeader literalRefinement
          valueShape range objectType
          (fun holds evaluation => by
            obtain ⟨rfl, unheaped⟩ :=
              naturalLet_unheaped literalRefinement valueShape range evaluation
            exact ⟨holds.1.writeOwned fresh unheaped, holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)
  | reference includes directContext_eq setterHeader valueShape arguments_eq reference
      objectTypes reorder fresh setterIncludes setters littleEndian _ nextRecursive =>
      exact LocatedEntryRelation.countedConstructorLetStripRecursive includes setterIncludes
        checkedProgramInput directContext_eq functionNames setterHeader setters littleEndian
        valueShape reference bounded
        (fun holds typed evaluation =>
          holds.constructorLet valueShape arguments_eq reference objectTypes reorder fresh
            typed.objectLocalsBoxed evaluation)
        CoveredFact.scalarSet CoveredFact.usizeSet (nextRecursive bounded)
  | unboxNarrow projectionIds_eq certificate boxing valueShape narrow fresh _ _ nextRecursive =>
      subst projectionIds_eq
      exact
        LocatedEntryRelation.countedUnboxLetRecursive certificate functionNames boxing
          (.narrow narrow) valueShape rfl
          (fun holds evaluation =>
            ⟨holds.1.writeOwned fresh (unboxLet_unheaped boxing valueShape evaluation).2,
              holds.2.1.write _ _, holds.2.2.write _ _⟩)
          (nextRecursive bounded)

/-- Soundness of `CoveredRunReady`: a counted simulation from `headroom` to `finalHeadroom` at the
covered fact (`CountedReturnRecursive`), for every program of `certified`, when the calls of the
names of `signatures` are `CoveredCallRuns` (`runs`) and the count 1 has room for `headroom`
(`bounded`), by the node rules `coveredDecCallRecursive`,
`coveredDecKnownCallRecursive`, `coveredIncRecursive`, `coveredProjectionLetRecursive` and
`coveredCallLetRecursiveAbove`. It is
`CoveredRunReady.countedReturnRecursiveAbove` at the premise that always holds. -/
theorem CoveredRunReady.countedReturnRecursive
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives
        directContext returnType lowered.function signatures frame finalHeadroom headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) (root : Option LexicalRoot := none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom (CoveredFact frame owned)
      code root :=
  CoveredRunReady.countedReturnRecursiveAbove checkedProgramInput directTarget functionNames
    compatibility (runs.above (above := fun _ _ _ => True)) (fun _ _ => trivial) ready bounded root

/-- A covered body of a generated callee, entered at the covered fact, is a
`CountedClightCallReturn`: `lower_countedCallClightCallReturn` with `CoveredRunReady` and
`CoveredCallRuns` in place of `CountedCallRunReady` and `CountedCallRuns`, and the covered fact
at the entry state in place of `CountsAtLeast`, when the count 1 has room for `headroom`. -/
theorem lower_coveredCallClightCallReturn
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom headroom
        owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallReturn program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result := by
  have directTarget : callee.directContext.target = Surface.TargetModel.lp64 := by
    rw [callee.context_eq, baseContext_eq]
    exact certified.clight.source.envelope.functionSection.directTarget_eq
  have directContext_eq :
      callee.directContext = {
        resolved.context runtimeBoundary with
        currentFunction := callee.declaration.name
        currentParameters := callee.declaration.params
      } := by
    rw [callee.context_eq, baseContext_eq]
  have compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility callee.directContext
        LP64ClightContext.context :=
    programNatLiteralTargetCompatibilityAtDeclaration certified directContext_eq rfl
  exact (CountedClightCallReturn.of_countedReturnRecursive callee
    (fun _ _ _ _ _ =>
      CoveredRunReady.countedReturnRecursive checkedProgramInput directTarget
        callee.functionNames compatibility runs ready bounded)
    bound
    (SourceStateTyped.of_bindParams callee.parameterTypes typed
      (SourceStateTyped.enter callee.directContext state) bound)
    entryFact execution).allArguments (bindParams_length_eq_of_some bound)
      callee.parameters_length

/-- The `CountedClightCallRun` of `lower_coveredCallClightCallReturn`: from every caller frame, the
call steps back to the caller with the result in the temporary. -/
theorem lower_coveredCallClightCallRun
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (checkedProgramInput : program.input = certified.program)
    (callee : GeneratedCallee program runtime)
    (baseContext_eq : callee.baseContext = resolved.context runtimeBoundary)
    (runs : CoveredCallRuns program runtime projectionIds primitives signatures)
    {headroom finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value} {owned : List FVarId}
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives callee.directContext
        callee.declaration.type callee.lowered.function signatures frame finalHeadroom headroom
        owned callee.code)
    (bounded : 1 + headroom < 2 ^ 31)
    {arguments : List CertiLean.Runtime.Value}
    {state entryState bodyState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (typed : ParametersTyped callee.declaration.params.toList arguments)
    (bound :
      bindParams (Runtime.model primitives) callee.declaration.params.toList arguments
        (Source.Model.enter state) = some entryState)
    (entryFact : CoveredFact frame owned entryState)
    (execution :
      Exec (Runtime.model primitives) .empty entryState callee.code
        (.returned result bodyState)) :
    CountedClightCallRun program runtime projectionIds callee.lowered.function
      (GeneratedValueType · callee.declaration.type) headroom finalHeadroom arguments state
      (Source.Model.leave state bodyState) result :=
  (lower_coveredCallClightCallReturn checkedProgramInput callee baseContext_eq runs ready bounded
    typed bound entryFact execution).callRun

/-- `CoveredRunReady` at another call relation: the constructors read `primitives` only through
`DecrementRefinement`, which does not read the calls (`decrementRefinement_withCall`), and through
the literal and unbox steps, which a call relation does not change. -/
theorem CoveredRunReady.withCall
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure}
    (call : Name → List CertiLean.Runtime.Value → CertiLean.Runtime.State →
      CertiLean.Runtime.State → CertiLean.Runtime.Value → Prop)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code) :
    CoveredRunReady certified program runtime projectionIds { primitives with call := call }
      directContext returnType caller signatures frame finalHeadroom headroom owned code := by
  induction ready with
  | «return» fvarId ready le owned_mem => exact .return fvarId ready le owned_mem
  | projection a b c d e f _ ih => exact .projection a b c d e f ih
  | inc a b c _ ih => exact .inc a b c ih
  | decCall a b c d _ ih => exact .decCall a (decrementRefinement_withCall b call) c d ih
  | persistentInc _ ih => exact .persistentInc ih
  | persistentDec a _ ih => exact .persistentDec (decrementRefinement_withCall a call) ih
  | call a notTail b c d e f g h i j _ ih => exact .call a notTail b c d e f g h i j ih
  | scalarLiteral a literalRefinement b c d j _ ih =>
      exact .scalarLiteral a literalRefinement b c d j ih
  | unbox a b boxing c d e j _ ih => exact .unbox a b ⟨boxing.box, boxing.unbox⟩ c d e j ih
  | scalarIf a b c _ ih => exact .scalarIf a b c ih
  | scalarSwitch a b c d _ ih => exact .scalarSwitch a b c d ih
  | decKnownCall a b c d e _ ih =>
      exact .decKnownCall a (decrementRefinement_withCall b call) c d e ih
  | boxedScalar a b literalRefinement c d e f _ ih =>
      exact .boxedScalar a b literalRefinement c d e f ih
  | natural a b literalRefinement c d e f _ ih => exact .natural a b literalRefinement c d e f ih
  | reference a b c d e f g h i j k l _ ih => exact .reference a b c d e f g h i j k l ih
  | unboxNarrow a b boxing c d e j _ ih =>
      exact .unboxNarrow a b ⟨boxing.box, boxing.unbox⟩ c d e j ih

/-- The owned parameters, read in a state where each parameter reads its argument, are the owned
arguments. -/
theorem filterMap_ownedArguments {read : FVarId → Option CertiLean.Runtime.Value} :
    ∀ {params : List (Param .impure)} {arguments : List CertiLean.Runtime.Value},
      params.length = arguments.length →
      (∀ param value, (param, value) ∈ params.zip arguments → read param.fvarId = some value) →
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow))
          (params.map (·.fvarId))).filterMap read =
        CertiLean.Runtime.ownedArguments (params.map (·.borrow)) arguments
  | [], [], _, _ => rfl
  | [], _ :: _, length, _ => by simp at length
  | _ :: _, [], length, _ => by simp at length
  | param :: params, value :: values, length, reads => by
      have rest := filterMap_ownedArguments (read := read) (params := params)
        (arguments := values) (by simpa using length)
        (fun other otherValue member => reads other otherValue (List.mem_cons_of_mem _ member))
      have head := reads param value List.mem_cons_self
      unfold CertiLean.Runtime.ownedArguments at rest ⊢
      cases borrow : param.borrow <;>
        simp only [List.map_cons, List.zip_cons_cons, List.filterMap_cons, borrow, head,
          Bool.false_eq_true, ↓reduceIte, rest]

/-- The covered fact at the entry of a callee, at every payload kind `kind`: binding parameters
with distinct names to the arguments, in the frame `Source.Model.enter state`, from a state at
`Entry` for the owned arguments and a frame, with `ChildrenPresent` and `State.KindHeap kind`,
gives `OwnedLocalsCovered` for the owned parameters and the frame, `ChildrenPresent` and
`State.KindHeap kind`: binding keeps the heap and the next address, and each owned parameter
reads its argument. -/
theorem CoveredFact.bindParams_kindHeap {primitives : Runtime.Primitives}
    {params : List (Param .impure)} {arguments frame : List CertiLean.Runtime.Value}
    {state entryState : CertiLean.Runtime.State} {kind : CertiLean.Runtime.Payload → Prop}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (bound :
      bindParams (Runtime.model primitives) params arguments (Source.Model.enter state) =
        some entryState)
    (entry :
      Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) arguments ++ frame) state
        state)
    (scope : Source.Ownership.Invariant.ChildrenPresent state ∧ state.KindHeap kind) :
    CertiLean.Runtime.OwnedLocalsCovered frame
        (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
        entryState ∧
      Source.Ownership.Invariant.ChildrenPresent entryState ∧ entryState.KindHeap kind := by
  obtain ⟨heap_eq, next_eq⟩ := CertiLean.Runtime.State.heap_next_of_bindParams bound
  have same : entryState = { state with locals := entryState.locals } := by
    cases entryState
    cases state
    simp only [Source.Model.enter] at heap_eq next_eq
    subst heap_eq
    subst next_eq
    rfl
  have reads := filterMap_ownedArguments (read := entryState.read)
    (bindParams_length_eq_of_some bound)
    (fun _ _ member => bindParams_read_of_mem_zip distinct bound member)
  refine ⟨?_, Source.Ownership.Invariant.ChildrenPresent.bindParams
    (state := Source.Model.enter state) scope.1 bound, ?_⟩
  · show Source.Ownership.Invariant.Entry (_ ++ frame) entryState entryState
    rw [reads, same]
    exact ⟨Source.Ownership.Invariant.Rel.refl _, entry.below, entry.covers, entry.live⟩
  · intro address object lookup
    rw [heap_eq] at lookup
    exact scope.2 address object lookup

/-- The covered fact at the entry of a callee: binding parameters with distinct names to the
arguments, in the frame `Source.Model.enter state`, from a state at `Entry` for the owned
arguments and a frame, in the heap scope, gives `CoveredFact` for the owned parameters and the
frame (`CoveredFact.bindParams_kindHeap` at constructor payloads). -/
theorem CoveredFact.bindParams {primitives : Runtime.Primitives}
    {params : List (Param .impure)} {arguments frame : List CertiLean.Runtime.Value}
    {state entryState : CertiLean.Runtime.State}
    (distinct : (params.map (·.fvarId.name)).Nodup)
    (bound :
      bindParams (Runtime.model primitives) params arguments (Source.Model.enter state) =
        some entryState)
    (entry :
      Source.Ownership.Invariant.Entry
        (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) arguments ++ frame) state
        state)
    (scope : Source.Ownership.Invariant.ChildrenPresent state ∧ state.CascadeHeap) :
    CoveredFact frame
      (CertiLean.Runtime.ownedArguments (params.map (·.borrow)) (params.map (·.fvarId)))
      entryState :=
  have entered := CoveredFact.bindParams_kindHeap distinct bound entry ⟨scope.1, scope.2.kindHeap⟩
  ⟨entered.1, entered.2.1, entered.2.2.cascadeHeap⟩

/-- Every synchronous release keeps `CountsFit`: it lowers counts by non-final decrements and
frees objects. -/
theorem CountsFit.release {headroom : Nat} {worklist worklist' : List CertiLean.Runtime.Value}
    {source later : CertiLean.Runtime.State} (fits : CountsFit headroom source)
    (release : CertiLean.Runtime.SynchronousRelease worklist source worklist' later) :
    CountsFit headroom later := by
  induction release with
  | refl => exact fits
  | tail step remaining ih =>
      apply ih
      cases step with
      | tagged => exact fits
      | uncounted => exact fits
      | nonfinal lookup decrement =>
          exact fits.replaceObject ((fits _ _ lookup).decrementNonfinal decrement)
      | final present isFinal children =>
          rename_i _ _ address _
          intro candidate found lookup
          by_cases same : candidate = address
          · subst same
            simp [CertiLean.Runtime.State.eraseObject, CertiLean.Runtime.Heap.erase_self]
              at lookup
          · simp only [CertiLean.Runtime.State.eraseObject,
              CertiLean.Runtime.Heap.erase_other _ _ _ same] at lookup
            exact fits candidate found lookup

/-- A nonpersistent `dec` with no known object count keeps `CountsFit`. -/
theorem CountsFit.decrement {headroom count : Nat} {value : CertiLean.Runtime.Value}
    {check : Bool} {source later : CertiLean.Runtime.State} (fits : CountsFit headroom source)
    (step : CertiLean.Runtime.ReferenceDecrement value count check false none source later) :
    CountsFit headroom later := by
  cases step with
  | taggedChecked => exact fits
  | genericHeap _ release => exact fits.release release

/--
**The source half of a covered call, for all programs, at every heap kind.** A run of a
`CoveredRunReady` body `code`, in every join environment, from a state at `OwnedLocalsCovered`
for the owned locals `owned` and the frame `frame`, with `ChildrenPresent` and
`State.KindHeap kind`, whose counts have room for `headroom` (`CountsFit`) below the largest count
(`bounded`), that returns `result` in `finalState`, ends at `Entry` for `result` and `frame` (at
`finalState` itself), with `ChildrenPresent` and `State.KindHeap kind`, with room for
`finalHeadroom`, when the calls keep `CertiLean.Runtime.CallContractWith` at
`State.KindHeap kind` and the borrow flags and costs of `signatures` (`contract`). It holds at
every payload kind `kind` of every constructor payload (`constructor`) whose payloads the release
cascade frees at the flags `closures` and `bigs` (`cascades`).

By induction on `ready`, inverting the run at each node (`Exec.return_iff`, `Exec.let_iff`,
`Exec.increment_iff`, `Exec.decrement_iff`): `return` by `OwnedLocalsCovered.returned`, the
projection by `OwnedLocalsCovered.write` and `CountsFit.write`, the `inc` by
`OwnedLocalsCovered.increment` and `CountsFit.increment` (whose room is that of
`State.KindHeap.increment`), the `dec` by `CoveredFact.decrement_kindHeap` and
`CountsFit.decrement`, the `dec` with a known object count by
`OwnedLocalsCovered.decrementKnownWith` at `ReleaseReady.of_kindHeap` and `CountsFit.release`, the
persistent nodes keep the state, the call by `OwnedLocalsCovered.call_frameWith`, the scalar
literal, the unbox and the boxed scalar by `OwnedLocalsCovered.writeOwned` and `CountsFit.write`,
and the stores after a constructor (`ScalarSetChain.exec_tail`) by `State.KindHeap.scalarSet` and
`CountsFit.scalarSet`, and `State.KindHeap.usizeSet` and `CountsFit.usizeSet`. -/
theorem CoveredRunReady.returnsAt
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure} {joins : JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    {kind : CertiLean.Runtime.Payload → Prop} {closures bigs : Bool}
    (constructor : ∀ objectFields usizeFields scalarBytes,
      kind (.constructor objectFields usizeFields scalarBytes))
    (cascades : ∀ payload, kind payload → payload.Cascades closures bigs)
    (contract :
      CertiLean.Runtime.CallContractWith (CertiLean.Runtime.State.KindHeap kind)
        (signatureFlagsCosts signatures) (signatureObjects signatures) primitives.call)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code)
    (fact :
      CertiLean.Runtime.OwnedLocalsCovered frame owned state ∧
        CertiLean.Source.Ownership.Invariant.ChildrenPresent state ∧ state.KindHeap kind)
    (boxed : ObjectLocalsBoxed directContext owned state)
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31)
    (execution :
      Exec (Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.KindHeap kind ∧ CountsFit finalHeadroom finalState ∧
      (Direct.isObjectType returnType = true →
        ∀ scalar, result ≠ .scalar scalar) := by
  induction ready generalizing state with
  | «return» fvarId ready le owned_mem =>
      obtain ⟨value, read, returned⟩ := (Exec.return_iff _ _ _ _ _).mp execution
      have read : state.read fvarId = some value := read
      cases returned
      refine ⟨fact.1.returned owned_mem read, fact.2.1, fact.2.2, fits.mono le, ?_⟩
      intro objectType scalar isScalar
      subst isScalar
      obtain ⟨localType, surfaceType, lookup, localEmission, resultEmission⟩ := ready
      rw [Direct.ofImpureType_of_isObjectType _ objectType] at resultEmission
      cases resultEmission
      have localObject := boxed owned_mem read lookup
      rw [Direct.isObjectType_of_ofImpureType localEmission] at localObject
      cases localObject
  | projection _ _ _ valueShape _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [valueShape] at evaluation
      obtain ⟨object, _, projection⟩ :=
        (EvalLet.objectProjection_iff _ _ _ _ _ _ _).mp evaluation
      cases projection
      exact ih ⟨fact.1.write fresh, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write_fresh fresh) (fits.write _ _) bounded nextExecution
  | @inc headroom owned objectId count check next _ _ _ _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have room : CountsFit count state := fits.mono (Nat.le_add_left count headroom)
      exact ih
        ⟨fact.1.increment read step, fact.2.1.increment step,
          fact.2.2.increment step fun address object references _ lookup single => by
            have own := room address object lookup
            rw [single] at own
            exact own⟩
        (by
          intro id scalar type member idRead lookup
          rw [CertiLean.Runtime.Increment.preserves_read _ _ _ _ _ _ step id] at idRead
          rcases List.mem_append.mp member with member | member
          · obtain rfl := List.eq_of_mem_replicate member
            rw [read] at idRead
            cases idRead
            cases step
          · exact boxed member idRead lookup)
        (fits.increment step) (by omega) nextExecution
  | @decCall headroom owned kept objectId check next _ decrementRefinement _ reorder _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := decrementRefinement.decrement step
      exact ih (CoveredFact.decrement_kindHeap fact cascades reorder read step)
        ((boxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.decrement step) bounded nextExecution
  | persistentInc _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.increment_iff _ _ _ _ _ _ _ _ _).mp execution
      cases step
      exact ih fact boxed fits bounded nextExecution
  | persistentDec decrementRefinement _ ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      cases decrementRefinement.decrement step
      exact ih fact boxed fits bounded nextExecution
  | @call headroom owned consumed kept declaration next signature ids callLet notTail
      signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder fresh
      resultBoxed _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      rw [callLet.value_eq] at evaluation
      obtain ⟨values, argumentsEvaluation, called⟩ := Source.evalLet_fap_inv evaluation
      have objects_eq := signatureObjects_of_eq signature_eq
      have boxedArguments :
          CertiLean.Runtime.ObjectArgumentsBoxed
            (signatureObjects signatures callLet.name).1 values := by
        rw [objects_eq]
        refine CallParameterTypes.objectArgumentsBoxed boxed parameterTypes ?_
          argumentsEvaluation
        intro id member
        rw [arguments_eq] at member
        obtain ⟨other, otherMember, same⟩ := List.mem_map.mp member
        cases same
        exact ownedIds _ otherMember
      rw [arguments_eq] at argumentsEvaluation
      obtain ⟨ownedValues, allocated⟩ :=
        coveredArguments_of_owned consumed_eq (fun id member => .inl (ownedIds id member)) fact.1
          argumentsEvaluation
      have flags_eq : signatureFlagsCosts signatures callLet.name =
          some (signature.callee.declaration.params.toList.map (·.borrow), signature.cost) := by
        simp [signatureFlagsCosts, signature_eq]
      obtain ⟨covered, children, cascade, fits', reads, boxedResult⟩ :=
        (fact.1.perm reorder).call_frameWith contract (fun _ _ _ heap => heap.write _ _) flags_eq
          fact.2 fits ownedValues allocated boxedArguments bounded called fresh
      rw [objects_eq] at boxedResult
      exact ih ⟨covered, children, cascade⟩
        (((boxed.of_read reads).subset fun _ member =>
            reorder.symm.subset (List.mem_append_right _ member)).write
          (by
            intro scalar type isScalar lookup
            cases objectResult : Direct.isObjectType signature.callee.declaration.type
            · exact resultBoxed objectResult type lookup
            · exact absurd isScalar (boxedResult objectResult scalar)))
        fits' (by omega) nextExecution
  | scalarLiteral _ literalRefinement valueShape scalarLiteral fresh localScalar _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, unheaped⟩ :=
        scalarLiteralLet_unheaped literalRefinement valueShape scalarLiteral evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun _ lookup => localScalar _ lookup) (fits.write _ _) bounded
        nextExecution
  | unbox _ _ boxing valueShape _ fresh localScalar _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, unheaped⟩ :=
        unboxLet_unheaped boxing valueShape evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun _ lookup => localScalar _ lookup) (fits.write _ _) bounded
        nextExecution
  | scalarIf _ _ _ _ ih | scalarSwitch _ _ _ _ _ ih =>
      obtain ⟨_, _, _, _, _, selection, bodyExecution⟩ :=
        (Exec.cases_iff _ _ _ _ _).mp execution
      obtain ⟨alternative, member, rfl⟩ := selectAlt?_mem selection
      exact ih alternative member fact boxed fits bounded bodyExecution
  | @decKnownCall headroom owned kept objectId check objects next _ decrementRefinement _ _ reorder _
      ih =>
      obtain ⟨value, later, read, step, nextExecution⟩ :=
        (Exec.decrement_iff _ _ _ _ _ _ _ _ _ _).mp execution
      have read : state.read objectId = some value := read
      have step := decrementRefinement.decrement step
      have ready := fact.1.perm reorder
      obtain ⟨covered, children, _, release⟩ := ready.decrementKnownWith fact.2.1
        (fun _ heap => CertiLean.Runtime.ReleaseReady.of_kindHeap ready List.mem_cons_self
          (heap ▸ read) fact.2.1 fact.2.2 cascades) read step
      exact ih ⟨covered, children, fact.2.2.release release⟩
        ((boxed.of_read step.preserves_read).subset fun _ member =>
          reorder.symm.subset (List.mem_cons_of_mem _ member))
        (fits.release release) bounded nextExecution
  | boxedScalar _ _ _ valueShape _ _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, rfl⟩ := valueShape.evalLet_result evaluation
      exact ih ⟨fact.1.writeOwnedShared fresh (by nofun) _, fact.2.1.write _ _, fact.2.2.write _ _⟩
        ((boxed.write fun isScalar _ => by cases isScalar).subset fun _ member => by
          rcases List.mem_append.mp member with copy | rest
          · exact (List.eq_of_mem_replicate copy) ▸ List.mem_cons_self
          · exact rest)
        (fits.write _ _) bounded nextExecution
  | natural _ _ literalRefinement valueShape range _ fresh _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have unscalar : ∀ scalar, value ≠ .scalar scalar := by
        rw [valueShape] at evaluation
        cases literalRefinement _ _ _ _ (EvalLet.literal_inv evaluation) with
        | natImmediate => nofun
        | natMPZ large =>
            rw [CertiLean.Runtime.smallNatBound_lean64] at large
            exact absurd (Nat.lt_trans range (by decide : UInt32.size < 2 ^ 63))
              (Nat.not_lt.mpr large)
      obtain ⟨rfl, unheaped⟩ := naturalLet_unheaped literalRefinement valueShape range evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun isScalar _ => absurd isScalar (unscalar _)) (fits.write _ _) bounded
        nextExecution
  | @reference headroom owned consumed kept declaration next info arguments _ _ _ _ valueShape
      arguments_eq reference objectTypes reorder fresh _ _ _ _ ih =>
      obtain ⟨evaluatedState, value, evaluation, letExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      have holds :=
        CoveredFact.constructorLet_kindHeap valueShape arguments_eq reference objectTypes reorder
          fresh fact constructor boxed evaluation
      rw [valueShape] at evaluation
      obtain ⟨values, -, rfl, rfl⟩ := EvalLet.referenceConstructor_eq reference evaluation
      obtain ⟨later, ⟨laterHolds, laterBoxed, laterFits⟩, nextExecution⟩ :=
        (ScalarSetChain.strip_chain declaration.fvarId next).exec_tail
          (fact := fun source =>
            (CertiLean.Runtime.OwnedLocalsCovered frame (declaration.fvarId :: kept) source ∧
              CertiLean.Source.Ownership.Invariant.ChildrenPresent source ∧
              source.KindHeap kind) ∧
            ObjectLocalsBoxed directContext (declaration.fvarId :: kept) source ∧
            CountsFit headroom source)
          (fun holds step => ⟨⟨holds.1.1.scalarSet step, holds.1.2.1.scalarSet step,
              holds.1.2.2.scalarSet constructor step⟩,
            holds.2.1.of_read step.preserves_read, holds.2.2.scalarSet step⟩)
          (fun holds step => ⟨⟨holds.1.1.usizeSet step, holds.1.2.1.usizeSet step,
              holds.1.2.2.usizeSet constructor step⟩,
            holds.2.1.of_read step.preserves_read, holds.2.2.usizeSet step⟩)
          ⟨holds,
            ((boxed.of_read (CertiLean.Runtime.State.read_allocateConstructor state info
                values)).subset fun _ member =>
              reorder.symm.subset (List.mem_append_right _ member)).write
              (fun isScalar _ => by cases isScalar),
            (fits.allocateConstructor bounded info values).write _ _⟩
          letExecution
      exact ih laterHolds laterBoxed laterFits bounded nextExecution
  | unboxNarrow _ _ boxing valueShape _ fresh localScalar _ ih =>
      obtain ⟨evaluatedState, value, evaluation, nextExecution⟩ :=
        (Exec.let_iff _ _ _ _ _ _).mp execution
      obtain ⟨rfl, unheaped⟩ := unboxLet_unheaped boxing valueShape evaluation
      exact ih ⟨fact.1.writeOwned fresh unheaped, fact.2.1.write _ _, fact.2.2.write _ _⟩
        (boxed.write fun _ lookup => localScalar _ lookup) (fits.write _ _) bounded
        nextExecution

/-- **The source half of a covered call, for all programs.** A run of a `CoveredRunReady` body
from the covered fact, `ObjectLocalsBoxed` and room for its headroom returns at `Entry` for the
result and the frame, in the heap scope (`ChildrenPresent` and `State.CascadeHeap`), with room for
its final headroom, when the calls keep `CertiLean.Runtime.CallContract`:
`CoveredRunReady.returnsAt` at constructor payloads. -/
theorem CoveredRunReady.returns
    {returnType : Expr} {caller : Clight.Function}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    {frame : List CertiLean.Runtime.Value} {finalHeadroom headroom : Nat}
    {owned : List FVarId} {code : Code .impure} {joins : JoinEnv}
    {state finalState : CertiLean.Runtime.State} {result : CertiLean.Runtime.Value}
    (contract :
      CertiLean.Runtime.CallContract (signatureFlagsCosts signatures)
        (signatureObjects signatures) primitives.call)
    (ready :
      CoveredRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom headroom owned code)
    (fact : CoveredFact frame owned state) (boxed : ObjectLocalsBoxed directContext owned state)
    (fits : CountsFit headroom state) (bounded : 1 + headroom < 2 ^ 31)
    (execution :
      Exec (Runtime.model primitives) joins state code (.returned result finalState)) :
    CertiLean.Source.Ownership.Invariant.Entry (result :: frame) finalState finalState ∧
      CertiLean.Source.Ownership.Invariant.ChildrenPresent finalState ∧
      finalState.CascadeHeap ∧ CountsFit finalHeadroom finalState ∧
      (Direct.isObjectType returnType = true →
        ∀ scalar, result ≠ .scalar scalar) := by
  have done := ready.returnsAt (kind := CertiLean.Runtime.Payload.Constructor) (closures := false)
    (bigs := false) (fun _ _ _ => ⟨_, _, _, rfl⟩) (fun _ constructor => .inl constructor)
    (CertiLean.Runtime.CallContractWith.imp contract (fun _ heap => heap.cascadeHeap)
      fun _ cascade => cascade.kindHeap)
    ⟨fact.1, fact.2.1, fact.2.2.kindHeap⟩ boxed fits bounded execution
  exact ⟨done.1, done.2.1, done.2.2.1.cascadeHeap, done.2.2.2⟩

end CertiLean.CompCert.V318.Concrete.Runtime
