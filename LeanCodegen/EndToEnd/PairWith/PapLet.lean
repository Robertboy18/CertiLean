/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.EndToEnd.PairWith.Closure
import LeanCodegen.Simulation.Concrete.Closure.LetRecursive

/-!
# The partial-application let of `pairWith`

The body of `pairWith` starts with the partial application `let _x.9 := pap pair x`. This module
builds, for the checked program `checked` of `EndToEnd.PairWith.Certificate`, the two records that
`LocatedEntryRelation.exists_papLetRun` takes besides the located entry:

* `papLetSetting`: the `PapLetSetting` of the lowered `pairWith` in the dispatcher runtime
  `dispatcher checked`, for the emitter context `pairWithContext` of `pairWith`'s body;
* `pairCallee`: the `PapLetCallee` of `pair` in `pairWithContext`, with the C function
  `pairSource` of `pair` and the code map `pairCode`, for every runtime interface;
* `pairWith_papLetRun`: `exists_papLetRun` at that let with these two records; the located entry,
  the evaluation of `x.7` and the typed source state remain hypotheses;
* `pairWith_papLetLocated`: with `LocatedEntryRelation.afterPapLet`, the located
  entry at the code after the let, after that run;
* `pairWithGlobals`, `pairWithGlobals_pair`: the arities of the three internalized declarations,
  with the arity of `pair`;
* `pairWith_papLetRecursive`: `papLetRecursive` at that let, for every primitive set whose partial
  applications are `closurePartialApply pairWithGlobals`.

Every computation is checked by the kernel (`decide +kernel`).
-/

namespace LeanCodegen.EndToEnd.PairWith

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.Simulation

/--
The emitter context of the body of `pairWith`: the context of `resolved` for the runtime boundary
`runtime`, with the internalized declaration of `pairWith` as the current function.
-/
def pairWithContext : Direct.Context :=
  { resolved.context runtime with
    currentFunction := internalPairWithDeclaration.name
    currentParameters := internalPairWithDeclaration.params }

/-- The function information that `Direct.requireFunction` returns for `pair` in `pairWithContext`. -/
def pairInfo : Direct.FunctionInfo :=
  okValue (Direct.requireFunction pairWithContext ``pair) (by decide +kernel)

/-- `Direct.requireFunction` returns `pairInfo` for `pair` in `pairWithContext`. -/
theorem requireFunction_pair :
    Direct.requireFunction pairWithContext ``pair = .ok pairInfo :=
  eq_okValue _ _

/-- The emitted C result type of `pair`. -/
def pairResultType : Surface.CType :=
  okValue pairInfo.resultType (by decide +kernel)

/-- The emitted C parameter types of `pair`. -/
def pairArgumentTypes : List Surface.CType :=
  okValue pairInfo.argumentTypes (by decide +kernel)

/-- The CompCert identifier of `pair`'s C function in the LP64 context. -/
def pairIdentifier : Clight.Ident :=
  (clightContext.identifier pairInfo.cName).get (by decide +kernel)

/-- The Clight type of `pair`'s C function. -/
def pairFunctionType : Clight.CType :=
  okValue (ToClight.ofType clightContext (.function pairResultType pairArgumentTypes))
    (by decide +kernel)

/-- The C function of `pair` as the source function of the partial application in `pairWith`. -/
def pairSource :
    PartialApplicationSourceFunction pairWithContext clightContext ``pair pairInfo where
  requireFunctionEmission := requireFunction_pair
  surfaceResultType := pairResultType
  surfaceArgumentTypes := pairArgumentTypes
  resultTypeEmission := eq_okValue _ _
  argumentTypesEmission := eq_okValue _ _
  identifier := pairIdentifier
  clightFunctionType := pairFunctionType
  identifierResolution := (Option.some_get _).symm
  functionTypeTranslation := eq_okValue _ _

/--
The code map of the concrete Clight model of `checked` for the runtime interface `interface` that
sends `pair` to the pointer at offset zero to the global block of `pairIdentifier`, or to
`Value.undefined` if `pairIdentifier` has no block, and every other name to `Value.undefined`.
-/
noncomputable def pairCode (interface : Concrete.Runtime.Interface) : Name → Value := fun name =>
  if name = ``pair then
    match (clightModel checked interface).findSymbol pairIdentifier with
    | some block => .pointer block Offset.zero
    | none => .undefined
  else .undefined

/--
The callee `pair` of the partial application in `pairWith`, in the concrete Clight model of
`checked` for every runtime interface `interface`, with the code map `pairCode interface`.
-/
noncomputable def pairCallee (interface : Concrete.Runtime.Interface) :
    PapLetCallee checked interface pairWithContext (pairCode interface) ``pair pairInfo where
  source := pairSource
  arityFit := by decide +kernel
  codePointer := by
    intro block found
    have found' : (clightModel checked interface).findSymbol pairIdentifier = some block := found
    simp only [pairCode, ↓reduceIte, found']

/--
The setting of the partial-application let of `pairWith`: the complete program `certified`, its
checked program `checked`, the dispatcher runtime `dispatcher checked`, the emitter context
`pairWithContext` and the lowered function `pairWithLowered.function`, with the closure
declarations `closureHeader` of `Config.lp64Facts.header`.
-/
noncomputable def papLetSetting :
    PapLetSetting programCertificate checked (dispatcher checked) pairWithContext
      pairWithLowered.function where
  input := checked_input
  includes := closureRuntimeIncludes_dispatcher checked
  header := closureHeader
  compatibility :=
    programNatLiteralTargetCompatibilityAtDeclaration
      (declaration := internalPairWithDeclaration) programCertificate rfl rfl
  allocationAbsent := allocationIdentifier_not_mem closureHeader
  setterAbsent := setterIdentifier_not_mem closureHeader

/--
At a located entry of the lowered `pairWith` in the dispatcher runtime of `checked`, for the
emitter context `pairWithContext`, whose code is the partial application `let _x.9 := pap pair x.7`
of the internalized `pairWith` followed by any `next`, where `x.7` evaluates to `values` in the
source state `sourceState`, the emitted code of the let has a `PapLetRun` for the callee
`pairSource` and the closure declarations `closureHeader`.
-/
theorem pairWith_papLetRun
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked (dispatcher checked))}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel checked (dispatcher checked))}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceJoins : JoinEnv}
    {sourceState : LeanCodegen.Runtime.State} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {values : List LeanCodegen.Runtime.Value}
    (located :
      LocatedEntryRelation checked (dispatcher checked) projectionIds
        pairWithContext pairWithLowered.function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.let (papLet 7 (.num `_x 9)) next) clightTail root)
    (evaluated :
      EvalArgs (LeanCodegen.Runtime.model primitives) sourceState [.fvar (uniqFVarId 7)] values)
    (sourceTyped : SourceStateTyped pairWithContext sourceState) :
    Nonempty
      (PapLetRun checked (dispatcher checked) projectionIds closureHeader pairSource
        (pairCode (dispatcher checked))
        ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
        (papLet 7 (.num `_x 9)) #[.fvar (uniqFVarId 7)] values) :=
  LocatedEntryRelation.exists_papLetRun papLetSetting (pairCallee _) located rfl
    (by decide +kernel) (fun member => absurd member (by simp)) evaluated sourceTyped

/--
At a located entry of the lowered `pairWith` as in `pairWith_papLetRun`, with Clight tail
`clightTail`, the emitted code of `let _x.9 := pap pair x.7` has a `PapLetRun` `run` after which
the located entry at `next` holds, with the same tail and root, in the lowering state and the
temporaries after the allocation statement, in `allocation.extend` and at `run.finalMemory` (the
fixed argument `x.7` is a variable, so the setter has no box setup, `PapLetRun.variableSetter`), for
the source state after the allocation of the closure of `pair` over `values` and the write of it to
`_x.9`.
-/
theorem pairWith_papLetLocated
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionStringTable : ToClight.StringTable}
    {functionContinuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))}
    {loweringState : ToClight.State}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked (dispatcher checked))}
    {targetTemps : ClightSemantics.TempEnvironment (clightModel checked (dispatcher checked))}
    {allocation : BlockAllocation} {targetMemory : Memory.State} {sourceJoins : JoinEnv}
    {sourceState : LeanCodegen.Runtime.State} {next : Code .impure}
    {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    {values : List LeanCodegen.Runtime.Value}
    (located :
      LocatedEntryRelation checked (dispatcher checked) projectionIds
        pairWithContext pairWithLowered.function functionStringTable functionContinuation
        loweringState targetLocals targetTemps allocation targetMemory sourceJoins sourceState
        (.let (papLet 7 (.num `_x 9)) next) clightTail root)
    (evaluated :
      EvalArgs (LeanCodegen.Runtime.model primitives) sourceState [.fvar (uniqFVarId 7)] values)
    (sourceTyped : SourceStateTyped pairWithContext sourceState) :
    ∃ run :
        PapLetRun checked (dispatcher checked) projectionIds closureHeader pairSource
          (pairCode (dispatcher checked))
          ⟨loweringState, targetLocals, targetTemps, allocation, targetMemory, sourceState⟩
          (papLet 7 (.num `_x 9)) #[.fvar (uniqFVarId 7)] values,
      LocatedEntryRelation checked (dispatcher checked) projectionIds
        pairWithContext pairWithLowered.function functionStringTable functionContinuation
        (LP64ClightContext.freshIdentifierSupply.certificate loweringState
          (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).finalState
        targetLocals
        (targetTemps.set
          (LP64ClightContext.freshIdentifierSupply.certificate loweringState
            (RuntimeHeaderClight.objectPointerType LP64ClightContext.context)).identifier
          run.execution.resultValue)
        allocation.extend run.finalMemory sourceJoins
        ((sourceState.allocateClosure ``pair pairInfo.signature.params.size values).1.write
          (papLet 7 (.num `_x 9)).fvarId
          (sourceState.allocateClosure ``pair pairInfo.signature.params.size values).2)
        next clightTail root := by
  obtain ⟨run⟩ := pairWith_papLetRun located evaluated sourceTyped
  obtain ⟨-, setterState_eq, finalTemps_eq, -, finalAllocation_eq⟩ := run.variableSetter (by simp)
  refine ⟨run, ?_⟩
  rw [← setterState_eq, ← finalTemps_eq, ← finalAllocation_eq]
  exact located.afterPapLet run rfl

/-- The arities of the three internalized declarations of `PairWith`: `pair`, `applyTo` and
`pairWith`. -/
def pairWithGlobals : GlobalInfo :=
  GlobalInfo.ofDecls
    [internalPairDeclaration, internalApplyToDeclaration, internalPairWithDeclaration]

/-- `pairWithGlobals` gives `pair` the arity of its emitted callee `pairInfo`. -/
theorem pairWithGlobals_pair :
    pairWithGlobals.functionArity ``pair = some pairInfo.signature.params.size := by
  decide +kernel

/--
For any primitive set `base` whose partial applications are answered by
`closurePartialApply pairWithGlobals`, the partial-application let `let _x.9 := pap pair x.7` of the
lowered `pairWith` in the dispatcher runtime of `checked` extends a `ClosureLocatedRecursive`
simulation of any continuation `next` at the site of `pairWithLowered` for `pairWithContext`, for
the code map `pairCode (dispatcher checked)`, to the let, with the same Clight tail and root (`papLetRecursive` with `papLetSetting` and `pairCallee`).
-/
theorem pairWith_papLetRecursive
    {base : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked (dispatcher checked))}
    {targetLocals : ClightSemantics.LocalEnvironment (clightModel checked (dispatcher checked))}
    {rootAllocation : BlockAllocation} {sourceJoins : JoinEnv}
    {sourceResult :
      ExecResult (LeanCodegen.Runtime.model (base.withPartialApply pairWithGlobals))}
    {next : Code .impure} {clightTail : List Clight.Statement} {root : Option LexicalRoot}
    (nextRecursive :
      ClosureLocatedRecursive
        ⟨base.withPartialApply pairWithGlobals, projectionIds, pairWithContext, pairWithLowered,
          functionContinuation, executionContinuation, targetLocals, rootAllocation, sourceJoins⟩
        sourceResult (pairCode (dispatcher checked)) next clightTail root) :
    ClosureLocatedRecursive
      ⟨base.withPartialApply pairWithGlobals, projectionIds, pairWithContext, pairWithLowered,
        functionContinuation, executionContinuation, targetLocals, rootAllocation, sourceJoins⟩
      sourceResult (pairCode (dispatcher checked)) (.let (papLet 7 (.num `_x 9)) next) clightTail
      root :=
  LocatedEntryRelation.papLetRecursive papLetSetting (pairCallee _)
    (fun application =>
      LeanCodegen.Runtime.PartialApplication.of_closurePartialApply pairWithGlobals_pair
        application)
    rfl (by decide +kernel) (fun member => absurd member (by simp)) nextRecursive

end LeanCodegen.EndToEnd.PairWith
