/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Body.Shaped
public import CertiLean.Simulation.Concrete.Heap.Counted.Cascade
public import CertiLean.Simulation.Concrete.Heap.Counted.ObjTag

/-!
# Run bodies that begin with object `cases`

`RunCasesReady … extra code`: a body that is a run (`LocalsRunReady`, `Heap/CountedCascade.lean`) on
the owned locals `owned` and the borrowed locals `borrowed` after a tree of object `cases`, emitted
as an `if` or a `switch` on `lean_obj_tag`, on locals that hold a constructor value
(`ObjectTagDiscriminant`) in every source state of the fact `extra` (`discriminantShape`). The
`cases` change no state, so `extra` holds at every one of them when it holds at the entry.

* `RunCasesReady.countedReturnRecursiveWith`: the counted simulation from `headroom` to
  `finalHeadroom` (`CountedReturnRecursive`) at the fact of
  `LocalsRunReady.countedReturnRecursiveWith` and `extra`, at every runtime with the object-tag
  layer (`ObjectTagLayer`) whose `lean_obj_tag` is not shadowed by a local (`objectTagAbsent`).
  Each `cases` is `countedObjectTagRecursive` (`Heap/Counted/ObjTag.lean`), and each run is
  `LocalsRunReady.countedReturnRecursiveWith` at the weaker fact.

Every program, owned and borrowed locals, headroom and fact `extra`.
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

/-- `RunCasesReady … returnType finalHeadroom pointers cells strict headroom owned borrowed extra
code`: `code` is a run (`LocalsRunReady`) at `headroom`, `owned` and `borrowed` after a tree of
object `cases` on locals that hold a constructor value in every source state of `extra`. -/
inductive RunCasesReady
    (certified :
      Program.Certificate moduleName declarationNames output resolved
        runtimeBoundary LP64ClightContext.context runtimeHeader main)
    (program : CheckedProgram)
    (runtime : Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (primitives : Runtime.Primitives)
    (directContext : Direct.Context)
    (returnType : Expr)
    (finalHeadroom : Nat)
    (pointers : List (Name × Clight.Ident))
    (cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident))
    (strict : Bool)
    (headroom : Nat)
    (owned borrowed : List FVarId)
    (extra : CertiLean.Runtime.State → Prop) :
    Code .impure → Prop where
  /-- A run. -/
  | run {code : Code .impure}
      (ready :
        LocalsRunReady certified program runtime projectionIds primitives directContext
          returnType finalHeadroom pointers cells strict headroom owned borrowed code) :
      RunCasesReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed extra code
  /-- `cases x` on a local `x` of object type that holds a constructor value in every source
  state of `extra`, whose alternatives emit no join points and are ready. -/
  | objectCases {typeName : Name} {resultType : Expr} {discriminant : FVarId}
      {alternatives : List (Alt .impure)} {discriminantType : Expr}
      (discriminantLookup : directContext.localType discriminant = some discriminantType)
      (objectType : Direct.isObjectType discriminantType = true)
      (discriminantShape :
        ∀ (sourceState : CertiLean.Runtime.State) (value : CertiLean.Runtime.Value),
          extra sourceState → sourceState.read discriminant = some value →
            ObjectTagDiscriminant sourceState value)
      (joinPoints :
        ∀ alternative ∈ alternatives,
          Direct.emitJoinPoints directContext alternative.getCode = .ok [])
      (armsReady :
        ∀ alternative ∈ alternatives,
          RunCasesReady certified program runtime projectionIds primitives directContext
            returnType finalHeadroom pointers cells strict headroom owned borrowed extra
            alternative.getCode) :
      RunCasesReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed extra
        (.cases (.mk typeName resultType discriminant ⟨alternatives⟩))

/--
**Soundness of `RunCasesReady`, for all programs.** At every runtime with the object-tag layer
`layer` whose `lean_obj_tag` is not shadowed by a local (`objectTagAbsent`), a `RunCasesReady`
body has the counted simulation from `headroom` to `finalHeadroom` (`CountedReturnRecursive`) at
the fact of `LocalsRunReady.countedReturnRecursiveWith` and `extra`, under the premises of that
theorem: `countedObjectTagRecursive` at each `cases`, and
`LocalsRunReady.countedReturnRecursiveWith` at the weaker fact at each run.
-/
theorem RunCasesReady.countedReturnRecursiveWith
    {returnType : Expr} {finalHeadroom : Nat}
    {pointers : List (Name × Clight.Ident)}
    {cells : List (Name × Expr × Clight.Ident × Clight.Ident × Clight.Ident × Clight.Ident)}
    {lowered : ToClight.LoweredFunction}
    {headroom : Nat} {owned borrowed : List FVarId} {strict : Bool}
    {extra : CertiLean.Runtime.State → Prop} {code : Code .impure}
    (ready :
      RunCasesReady certified program runtime projectionIds primitives directContext returnType
        finalHeadroom pointers cells strict headroom owned borrowed extra code)
    (checkedProgramInput : program.input = certified.program)
    (directTarget : directContext.target = Surface.TargetModel.lp64)
    (functionNames :
      OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
        (model := clightModel program runtime)
        (clightContext := LP64ClightContext.context)
        directContext lowered.function)
    (compatibility :
      RuntimeRefinement.NatLiteralTargetCompatibility directContext LP64ClightContext.context)
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel program runtime)}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel program runtime)}
    {rootAllocation : BlockAllocation}
    {reserved : Block → Prop}
    {rootMemory : Memory.State}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (Runtime.model primitives)}
    {staticValue : Name → SourceValue}
    (placed :
      (StaticValues.mk pointers staticValue).PlacedAt directContext program.input reserved
        rootAllocation rootMemory)
    (reads :
      ∀ entry ∈ pointers, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (notLocal :
      ∀ entry ∈ pointers,
        entry.2 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (cellsTyped : ∀ entry ∈ cells, GeneratedValueType (staticValue entry.1) entry.2.1)
    (filled :
      ∀ entry ∈ cells,
        RootFrame.OnceFilled (some ⟨reserved, rootMemory, default⟩) program.input rootAllocation
          (staticValue entry.1) entry.2.2.2.1 entry.2.2.2.2.1 entry.2.2.2.2.2)
    (cellReads :
      ∀ entry ∈ cells, ∀ {arguments state finalState result},
        primitives.call entry.1 arguments state finalState result →
          finalState = state ∧ result = staticValue entry.1)
    (cellsNotLocal :
      ∀ entry ∈ cells,
        ∀ identifier ∈ [entry.2.2.1, entry.2.2.2.1, entry.2.2.2.2.1, entry.2.2.2.2.2],
        identifier ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (callsNotLocal :
      ∀ entry ∈ program.input.definitions,
        entry.1 ∉ (lowered.function.parameters ++ lowered.function.variables).map Prod.fst)
    (layer : ObjectTagLayer program runtime)
    (objectTagAbsent : targetLocals layer.ids.objectTag = none) :
    CountedReturnRecursive program runtime primitives projectionIds directContext lowered
      functionContinuation executionContinuation targetLocals rootAllocation reserved rootMemory
      returnType sourceJoins sourceResult headroom finalHeadroom
      (fun state =>
        (CertiLean.Runtime.OwnedPersistentReady owned borrowed [] state ∧
          ∀ name ∈ pointers.map Prod.fst ++ cells.map Prod.fst,
            state.Persistent (staticValue name)) ∧ extra state) code := by
  obtain ⟨includes, ids, slice, identifier, leanObjectType⟩ := layer
  obtain ⟨base, runtime_eq⟩ : ∃ base, runtime = IsScalarRuntimeLayer.extend base :=
    ⟨runtime, (IsScalarRuntimeLayer.extend_eq_of_includes includes).symm⟩
  subst runtime_eq
  induction ready generalizing executionContinuation with
  | run ready =>
      have arm :=
        LocalsRunReady.countedReturnRecursiveWith (functionContinuation := functionContinuation)
          (executionContinuation := executionContinuation) (targetLocals := targetLocals)
          (rootAllocation := rootAllocation) (reserved := reserved) (rootMemory := rootMemory)
          (sourceJoins := sourceJoins) (sourceResult := sourceResult) ready checkedProgramInput
          directTarget functionNames compatibility placed reads notLocal cellsTyped filled
          cellReads cellsNotLocal callsNotLocal
      intro reservedValid rootAvoids rootBelow localsUnreserved _ _ _ _ _ located counts held
        sourceTyped rootExtension rootFrame execution
      exact arm reservedValid rootAvoids rootBelow localsUnreserved located counts held.1
        sourceTyped rootExtension rootFrame execution
  | objectCases discriminantLookup objectType discriminantShape joinPoints _ ih =>
      exact LocatedEntryRelation.countedObjectTagRecursive slice identifier leanObjectType
        compatibility objectTagAbsent discriminantLookup objectType
        (.of_shape slice fun sourceState value held read =>
          discriminantShape sourceState value held.2 read)
        joinPoints fun alternative member armContinuation armCall => by
          have arm := ih alternative member (executionContinuation := armContinuation)
          unfold CountedReturnRecursive at arm
          rw [armCall] at arm
          exact arm

end CertiLean.CompCert.V318.Concrete.Runtime
