/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Heap.Covered.ReadKeeping

/-!
# Reads of the tables of a unit after covered nodes

`PersistentReadReady` (`Heap/PersistentRead.lean`) takes the ground and once reads of the tables
`pointers` and `cells` only at the head of a body. `ReadRunReady` also takes them after a
projection `let`, a persistent `inc` and a call `let` of a covered body: every such node keeps
the covered fact together with a kept fact (`CoveredKeeps`), and the reads after it keep both.

* `ReadRunReady.countedReturnRecursiveAboveWith`: the counted simulation of every body of
  `ReadRunReady` at the covered fact together with a kept fact under which the values of the
  tables are persistent.

It holds for every program, function, table, body and fact.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean
open CertiLean.EmitC
open CertiLean.EmitC.Simulation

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

/--
`ReadRunReady … returnType caller signatures frame finalHeadroom pointers cells headroom owned
code`: `code` is a body of `PersistentReadReady` (reads of the tables `pointers` and `cells`, then
a covered body) after a run of projection `let`s, persistent `inc`s and call `let`s with the
premises of `CoveredRunReady.projection`, `CoveredRunReady.persistentInc` and
`CoveredRunReady.call`.
-/
inductive ReadRunReady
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
    (finalHeadroom : Nat)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident)) :
    Nat → List FVarId → Code .impure → Prop where
  /-- A body of `PersistentReadReady`. -/
  | persistent {headroom : Nat} {owned : List FVarId} {code : Code .impure}
      (ready :
        PersistentReadReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned code) :
      ReadRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned code
  /-- `let y := x.i; next` as `CoveredRunReady.projection`. -/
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
        ReadRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      ReadRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.let declaration next)
  /-- A persistent `inc`, which keeps the state. -/
  | persistentInc {headroom : Nat} {owned : List FVarId} {objectId : FVarId} {count : Nat}
      {check : Bool} {next : Code .impure}
      (nextReady :
        ReadRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom owned next) :
      ReadRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells headroom owned
        (.inc objectId count check true next)
  /-- A call `let y := f ids` as `CoveredRunReady.call`. -/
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
        ReadRunReady certified program runtime projectionIds primitives directContext
          returnType caller signatures frame finalHeadroom pointers cells headroom
          (declaration.fvarId :: kept) next) :
      ReadRunReady certified program runtime projectionIds primitives directContext
        returnType caller signatures frame finalHeadroom pointers cells
        (headroom + signature.cost) owned (.let declaration next)

/-- **Soundness of `ReadRunReady` at the covered fact together with a kept fact.** For a fact
`keeps` that every step of a covered body keeps (`keeping`), under which every value of the tables
`pointers` and `cells` is persistent (`persists`), and calls of the names of `signatures` that run
from the source states where `keeps` holds (`runs`), every body of `ReadRunReady` at `headroom` has
the counted simulation from `headroom` to `finalHeadroom` at the covered fact together with
`keeps`, for every program of `certified`, under the premises of the reads of
`CoveredReadReady.countedReturnRecursiveAboveWith`: a body of `PersistentReadReady` by
`PersistentReadReady.countedReturnRecursiveOf` over `CoveredReadReady.countedReturnRecursiveAboveWith`,
and the nodes by the node rules of `CoveredRunReady.countedReturnRecursiveAboveWith`. -/
theorem ReadRunReady.countedReturnRecursiveAboveWith
    {keeps : CertiLean.Runtime.State → Prop} (keeping : CoveredKeeps primitives keeps)
    {above : (Block → Prop) → BlockAllocation → Memory.State → Prop}
    {signatures : Name → Option (CountedSignature certified program runtime)}
    (runs :
      CoveredCallRunsAboveWith keeps above program runtime projectionIds primitives signatures)
    {returnType : Expr} {finalHeadroom : Nat} {frame : List CertiLean.Runtime.Value}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident)}
    {staticValue value : Name → SourceValue}
    (persists :
      ∀ {state : CertiLean.Runtime.State}, keeps state →
        (∀ entry ∈ pointers, state.Persistent (staticValue entry.1)) ∧
          ∀ entry ∈ cells, state.Persistent (value entry.1))
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    (aboveAt :
      ∀ {allocation : BlockAllocation} {memory : Memory.State},
        rootAllocation.Extends allocation → rootMemory.PreservesReservedBlocks reserved memory →
          above (fun block => LocalBlock targetLocals block ∨ reserved block) allocation memory)
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (valueTyped : ∀ entry ∈ cells, GeneratedValueType (value entry.1) entry.2.1)
    (filled :
      ∀ {name : Name} {type : Expr} {slot cell : Clight.Ident}, (name, type, slot, cell) ∈ cells →
        ∀ {init : Clight.Ident} {initBlock : Block},
          (Global.ofProgram program.input).findSymbol init = some initBlock →
            RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input
              rootAllocation (value name) slot cell init)
    (onceReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = value entry.1)
    {headroom : Nat} {owned : List FVarId} {code : Code .impure}
    (ready :
      ReadRunReady certified program runtime projectionIds primitives directContext
        returnType lowered.function signatures frame finalHeadroom pointers cells headroom owned
        code)
    (bounded : 1 + headroom < 2 ^ 31) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state => CoveredFact frame owned state ∧ keeps state) code := by
  induction ready generalizing executionContinuation with
  | persistent ready =>
      exact ready.countedReturnRecursiveOf (keeps := keeps) keeping persists
        (fun covered bounded => covered.countedReturnRecursiveAboveWith keeping runs
          checkedProgramInput directTarget functionNames compatibility aboveAt placed reads
          namesNodup valueTyped filled onceReads bounded)
        checkedProgramInput directTarget placed reads namesNodup valueTyped filled onceReads
        functionNames compatibility runs aboveAt bounded
  | projection projectionIds_eq certificate composites_eq valueShape objectType fresh _
      nextRecursive =>
      subst projectionIds_eq
      exact LocatedEntryRelation.coveredProjectionLetRecursiveWith keeping certificate
        composites_eq functionNames compatibility valueShape objectType fresh
        (nextRecursive bounded)
  | persistentInc _ nextRecursive =>
      exact LocatedEntryRelation.countedPersistentIncRecursive (nextRecursive bounded)
  | call callLet notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq
      ownedIds reorder fresh _ _ nextRecursive =>
      exact LocatedEntryRelation.coveredCallLetRecursiveAboveWith keeping runs aboveAt callLet
        notTail signature_eq arguments_eq parameterTypes resultTyped consumed_eq ownedIds reorder
        fresh bounded (nextRecursive (by omega))

end CertiLean.CompCert.V318.Concrete.Runtime
