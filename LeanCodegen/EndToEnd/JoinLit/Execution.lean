/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.EndToEnd.JoinLit.Call
import LeanCodegen.EndToEnd.JoinLit.Jump
import LeanCodegen.Simulation.Entry.Ordinary
import LeanCodegen.EndToEnd.ParameterEntry
import LeanCodegen.Source.Clight
import LeanCodegen.Tactic.CodeReady

/-!
# The generated C function of `joinLit` runs its join point

The body of `joinLit` declares the join point `_jp.3`, whose body compares its parameter `_y.4`
with `0` by `UInt8.decEq` and returns `1` or `_y.4`, and then jumps to it from both arms of a
`cases` on `b`, with `x` or with the literal `3`. This module composes the located recursive
body simulation of that body from the steps of its nodes, at lexical entries anchored at
`lexicalRoot`:

* `joinBodyRecursive`, the join body at the unanchored root: `LocatedRecursiveWith.scalarLet` for
  `_x.5 := 0` and `_x.7 := 1`, `decEqLetRecursive` for the call of `UInt8.decEq`, the scalar
  two-constructor cases `LocatedRecursiveWith.scalarTwoConstructor` on `_x.6`, and
  `LocatedRecursiveWith.returnLocal`;
* `recursive`, the whole body under the Clight join tail of the emitted function:
  `joinPointRecursive`, the scalar two-constructor cases before that tail
  `LocatedRecursiveWith.scalarTwoConstructor` on `b`, `LocatedRecursiveWith.scalarLet` for
  `_x.8 := 3`, and
  the jump step `JoinLit.jumpRecursive`, which lifts `joinBodyRecursive` to the anchored root.

The root runtime invariant at the function entry is anchored at `lexicalRoot`
(`AllocationRootRuntimeInvariant.ofFunctionEntryAt`), and `bodyCertificate` is the exact
body certificate of the emitted function from `body_of_locatedJoins`. `execution` is the
closed theorem: for every runtime interface, every Boolean `b` and byte `x`, and every source
execution of the body from the entry state binding `b` and `x`, the call of the Clight function
on the bytes of `b` and `x` takes Clight1 steps to a state related to the source result.
`returns` reads off the result of the call: it returns `joinLit b x`.

Kept while `lake exe certify` selects no fragment for `joinLit` (a join point):
this module is the sole evidence for a join point and its jump.
-/

namespace LeanCodegen.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation

noncomputable section

/-! ## The function entry -/

-- The Clight type `uint8_t` of the parameters and locals of `joinLit`.
export LeanCodegen.EmitC.ScalarClight (uint8Type)

/-- The checked lowering binding of the parameter `b`. -/
def bBinding : ToClight.LocalBinding where
  sourceName := "v_b_1_"
  identifier := LP64ClightContext.sourceIdentifier "v_b_1_"
  type := uint8Type
  kind := .variable

/-- The checked lowering binding of the parameter `x`. -/
def xBinding : ToClight.LocalBinding where
  sourceName := "v_x_2_"
  identifier := LP64ClightContext.sourceIdentifier "v_x_2_"
  type := uint8Type
  kind := .variable

theorem lowered_parameters :
    lowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_b_1_", uint8Type),
        (LP64ClightContext.sourceIdentifier "v_x_2_", uint8Type)] := by
  kernel_rfl

theorem startState_locals : startState.locals = [xBinding, bBinding] := by
  kernel_rfl

codegen_certificate namesNodup

/--
After `function_entry1`, the local block of each parameter holds its argument.
-/
theorem entry_parameters
    {runtime : Concrete.Runtime.Interface}
    {b x : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [.int b.toUInt32, .int x.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    (∃ block,
      entryLocals bBinding.identifier = some (block, bBinding.type) ∧
        Memory.dereference uint8Type entryMemory block Offset.zero .full
          (.int b.toUInt32)) ∧
    (∃ block,
      entryLocals xBinding.identifier = some (block, xBinding.type) ∧
        Memory.dereference uint8Type entryMemory block Offset.zero .full
          (.int x.toUInt32)) := by
  have injective : entryLocals.BlocksInjective :=
    Laws.functionEntryLocalBlocksInjective checked runtime entry
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      rw [lowered_parameters] at parameters
      cases parameters with
      | cons memory bIdentifier bType rest bValue values bBlock
          bMemory bFinal bLookup bAssignment bTail =>
      cases bTail with
      | cons _ xIdentifier xType rest xValue values xBlock xMemory xFinal
          xLookup xAssignment xTail =>
      cases xTail
      have bX : bBlock ≠ xBlock := fun same =>
        absurd (sourceIdentifier_eq_iff.mp (injective bLookup xLookup same))
          (by decide)
      refine ⟨⟨bBlock, bLookup, ?_⟩, ⟨xBlock, xLookup, ?_⟩⟩
      · exact
          Memory.assign_preserves_other_dereference bX.symm xAssignment
            (Memory.assign_readback_of_canonical (chunk := .int8Unsigned) rfl
              (by
                simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits,
                  FixedWidth.zeroExtend, uint8Type])
              bAssignment)
      · exact
          Memory.assign_readback_of_canonical (chunk := .int8Unsigned) rfl
            (by
              simp [Scalar.CanonicalFor, Word32.cast, Word32.ofBits,
                FixedWidth.zeroExtend, uint8Type])
            xAssignment

/-! ## The source entry state -/

/-- The entry state binds no local other than the two parameters. -/
theorem entryState_read_none {b : Bool} {x : UInt8} {fvarId : FVarId}
    (notB : fvarId.name ≠ (uniqFVarId 1).name) (notX : fvarId.name ≠ (uniqFVarId 2).name) :
    (boolByteEntryState b x).read fvarId = none := by
  simp [-uniqFVarId, boolByteEntryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read, LeanCodegen.Runtime.State.empty,
    notB, notX]

codegen_certificate localType (name := b_localType)
    (fvar := uniqFVarId 1) (type := ImpureType.uint8)

codegen_certificate localType (name := x_localType)
    (fvar := uniqFVarId 2) (type := ImpureType.uint8)

/-- The entry state is typed by the compiler context. -/
theorem entryState_typed (b : Bool) (x : UInt8) :
    SourceStateTyped directContext (boolByteEntryState b x) := by
  intro localId sourceValue read
  by_cases sameB : localId.name = (uniqFVarId 1).name
  · cases fvarId_eq_of_name_eq sameB
    rw [boolByteEntryState_read_b] at read
    cases read
    exact ⟨uint8, b_localType, .scalar (.uint8 b.toUInt8)⟩
  by_cases sameX : localId.name = (uniqFVarId 2).name
  · cases fvarId_eq_of_name_eq sameX
    rw [boolByteEntryState_read_x] at read
    cases read
    exact ⟨uint8, x_localType, .scalar (.uint8 x)⟩
  rw [entryState_read_none sameB sameX] at read
  cases read

/-! ## The root invariant at the function entry -/

/--
`joinLit` calls `UInt8.decEq`, of arity two; the constructors `false` and `true` of `Bool`
have the tags `0` and `1`.
-/
def globals : GlobalInfo where
  functionArity name := if name = ``UInt8.decEq then some 2 else none
  constructorTags name :=
    if name = ``Bool.false ∨ name = ``Bool.true then [0, 1] else []

theorem globalsCovered : Readiness.ContextCoversGlobals directContext globals :=
  .ofSingleFunction (fun _ => rfl) decEqInformation (by kernel_rfl) rfl rfl
    ⟨⟨.uint8, rfl⟩, ⟨.uint8, rfl⟩, ⟨.uint8, rfl⟩, trivial⟩

theorem bLookup :
    ToClight.findLocal? "v_b_1_" startState.locals = some bBinding := by
  rw [startState_locals]
  simp [ToClight.findLocal?, bBinding, xBinding]

theorem xLookup :
    ToClight.findLocal? "v_x_2_" startState.locals = some xBinding := by
  rw [startState_locals]
  simp [ToClight.findLocal?, xBinding]

theorem uint8Translation :
    ToClight.ofType LP64ClightContext.context .uint8 = .ok uint8Type := by
  kernel_rfl

/-- The checked binding of the parameter `b` at `_start`. -/
def bOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      startState (uniqFVarId 1) where
  sourceName := "v_b_1_"
  sourceSurfaceType := .uint8
  binding := bBinding
  localEmission := b_local
  bindingLookup := bLookup
  typeTranslation := uint8Translation
  variableKind := rfl

/-- The checked binding of the parameter `x` at `_start`. -/
def xOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      startState (uniqFVarId 2) where
  sourceName := "v_x_2_"
  sourceSurfaceType := .uint8
  binding := xBinding
  localEmission := x_local
  bindingLookup := xLookup
  typeTranslation := uint8Translation
  variableKind := rfl

/-- The source parameters are read from their generated locals at entry. -/
def parameterReads
    {runtime : Concrete.Runtime.Interface}
    (b : Bool) (x : UInt8)
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {entryMemory : Memory.State}
    (bBlock xBlock : Block)
    (bLocal :
      entryLocals bBinding.identifier = some (bBlock, bBinding.type))
    (bStored :
      Memory.dereference uint8Type entryMemory bBlock Offset.zero .full
        (.int b.toUInt8.toUInt32))
    (xLocal : entryLocals xBinding.identifier = some (xBlock, xBinding.type))
    (xStored :
      Memory.dereference uint8Type entryMemory xBlock Offset.zero .full
        (.int x.toUInt32)) :
    ScopedCapturedReadBoundary checked runtime directContext
      (Scope.empty.addParams lexicalRoot.parameters) startState entryLocals
      entryTemps (BlockAllocation.entry entryMemory.nextBlock) entryMemory
      (boolByteEntryState b x) where
  capture {fvarId} {sourceValue} _ sourceRead :=
    if sameB : fvarId.name = (uniqFVarId 1).name then by
      cases fvarId_eq_of_name_eq sameB
      rw [boolByteEntryState_read_b] at sourceRead
      cases sourceRead
      exact {
        sourceName := "v_b_1_"
        sourceSurfaceType := .uint8
        sourceBinding := bBinding
        readBlock := bBlock
        targetValue := .int b.toUInt8.toUInt32
        argumentEmission := b_local
        sourceBindingLookup := bLookup
        sourceTypeTranslation := uint8Translation
        sourceKind := rfl
        sourceLocalLookup := bLocal
        valueRelated := {
          representation := .uint8 b.toUInt8
          allocated := trivial }
        targetObjectCasted := fun surface => by cases surface
        evaluation := .lvalue (.local bLocal) bStored }
    else if sameX : fvarId.name = (uniqFVarId 2).name then by
      cases fvarId_eq_of_name_eq sameX
      rw [boolByteEntryState_read_x] at sourceRead
      cases sourceRead
      exact {
        sourceName := "v_x_2_"
        sourceSurfaceType := .uint8
        sourceBinding := xBinding
        readBlock := xBlock
        targetValue := .int x.toUInt32
        argumentEmission := x_local
        sourceBindingLookup := xLookup
        sourceTypeTranslation := uint8Translation
        sourceKind := rfl
        sourceLocalLookup := xLocal
        valueRelated := {
          representation := .uint8 x
          allocated := trivial }
        targetObjectCasted := fun surface => by cases surface
        evaluation := .lvalue (.local xLocal) xStored }
    else
      absurd sourceRead (by
        rw [entryState_read_none sameB sameX]
        simp)

/-- The source identifiers of the lowering state at `_start` agree. -/
codegen_certificate startState_identifiers

/-- The `cases` of the join body has one alternative for each constructor of `Bool`. -/
theorem joinCasesReady :
    CasesReady globals
      (.mk ``UInt8 uint8 (uniqFVarId 5) #[
        .ctorAlt (constructor ``Bool.false 0) (.return (uniqFVarId 3)),
        .ctorAlt (constructor ``Bool.true 1)
          (.let (literalLet 6 (.num `_x 7) 1) (.return (uniqFVarId 6)))]) := by
  cases_ready [globals, constructor]

/-- The `cases` on `b` has one alternative for each constructor of `Bool`. -/
theorem continuationCasesReady :
    CasesReady globals
      (.mk ``UInt8 uint8 (uniqFVarId 1) #[
        .ctorAlt (constructor ``Bool.false 0) (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 2)]),
        .ctorAlt (constructor ``Bool.true 1)
          (.let (literalLet 8 (.num `_x 8) 3)
            (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 8)]))]) := by
  cases_ready [globals, constructor]

/--
The compiler readiness of the body: the join point, whose body binds two literals and the call
of `UInt8.decEq` and cases on its result, and the `cases` on `b` whose arms jump to it.
-/
theorem codeReady :
    CodeReady globals RuntimeLimits.lean64
      (Scope.empty.addParams lexicalRoot.parameters) lexicalRoot.body := by
  rw [lexicalRoot_body]
  refine .joinPoint ?_ ?_ ?_
    (.letDecl ?_ ?_
      (.letDecl ?_ ?_
        (.cases ?_ joinCasesReady fun alternative member => ?_)))
    (.cases ?_ continuationCasesReady fun alternative member => ?_)
  all_goals
    first
    | (simp only [Cases.alts, List.mem_cons, List.not_mem_nil,
          or_false] at member
       rcases member with rfl | rfl
       all_goals
         refine .constructor
           (by simp [CtorReady, constructor, RuntimeLimits.lean64]) ?_
         first
         | refine .return ?_
         | refine .letDecl ?_ ?_ (.return ?_)
         | refine .jump ?_ ?_
         | refine .letDecl ?_ ?_ (.jump ?_ ?_))
    | skip
  all_goals
    simp [Scope.Fresh, Scope.addJoin, Scope.addParams, Scope.addParam,
      Scope.addVariable, Scope.empty, lexicalRoot, internalParameters,
      parameter, joinTarget, joinDeclaration, joinBody, literalLet, testLet,
      LetReady, LiteralTypeReady, ArgsReady, Every, ArgReady, ParamsFresh,
      ParamsDistinctFrom, globals, Cases.discr,
      FunDecl.fvarId, FunDecl.params]
  all_goals rfl

/-- The body contains no self call. -/
theorem selfCallsReady :
    Readiness.CodeSelfCallsReady directContext.currentFunction
      directContext.currentParameters.toList code := by
  refine .joinPoint
    (.letDecl trivial
      (.letDecl (fun same => absurd same (by decide +kernel)) (.cases ?_)))
    (.cases ?_)
  · intro alternative member
    simp only [Cases.alts, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl
    · exact .constructor .return
    · exact .constructor (.letDecl trivial .return)
  · intro alternative member
    simp only [Cases.alts, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl
    · exact .constructor .jump
    · exact .constructor (.letDecl trivial .jump)

/-- The body creates no partial application. -/
def partialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) directContext LP64ClightContext.context
      code :=
  .joinPoint
    (.letDecl ()
      (.letDecl ()
        (.cases
          (.cons (.constructor .return)
            (.cons (.constructor (.letDecl () .return)) .nil)))))
    (.cases
      (.cons (.constructor .jump)
        (.cons (.constructor (.letDecl () .jump)) .nil)))

/-- The body creates no partial application in the generated function. -/
def partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady directContext
      LP64ClightContext.context lowered.function code :=
  .joinPoint
    (.letDecl ()
      (.letDecl ()
        (.cases
          (.cons (.constructor .return)
            (.cons (.constructor (.letDecl () .return)) .nil)))))
    (.cases
      (.cons (.constructor .jump)
        (.cons (.constructor (.letDecl () .jump)) .nil)))

/--
The root runtime invariant of `joinLit` at its function entry, with lexical entries anchored at
`lexicalRoot`.
-/
theorem rootInvariant
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {b : Bool} {x : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [.int b.toUInt8.toUInt32, .int x.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    AllocationRootRuntimeInvariant checked runtime projectionIds
      directContext lowered.function startState entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
      (boolByteEntryState b x) code (some lexicalRoot) := by
  obtain ⟨⟨bBlock, bLocal, bStored⟩, ⟨xBlock, xLocal, xStored⟩⟩ :=
    entry_parameters entry
  exact
    AllocationRootRuntimeInvariant.ofFunctionEntryAt lexicalRoot
      (GeneratedFunctionStateRelation.ofEmptyHeap rfl rfl
        (Memory.functionEntry_localAllocationInvariant _ _ entry))
      globals globalsCovered codeReady
      (.cons bOrigin (.cons xOrigin .nil))
      (parameterReads b x bBlock xBlock bLocal bStored xLocal xStored)
      { loweringIdentifiers := startState_identifiers
        localNamesInjective :=
          localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
            (by decide +kernel)
        localBlocksInjective :=
          Laws.functionEntryLocalBlocksInjective checked runtime entry
        functionAllocation :=
          ⟨allocator checked runtime,
            [.int b.toUInt8.toUInt32, .int x.toUInt32], initialMemory,
            entryTemps, entryMemory, entry⟩ }

/-- `joinLit`'s generated root, entered with exactly the entry memory. -/
theorem rootEnvironment
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {b : Bool} {x : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [.int b.toUInt8.toUInt32, .int x.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    RootEnvironment checked runtime projectionIds
      directContext lowered continuation entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) JoinEnv.empty
      (boolByteEntryState b x) code (placement continuation)
      (fun memory => memory = entryMemory) (some lexicalRoot) where
  entryInvariant _ atEntry := by
    subst atEntry
    exact rootInvariant projectionIds entry

codegen_certificate requireFunction_eq

/-- The exact located root of `joinLit`'s generated body, anchored at `lexicalRoot`. -/
theorem locatedRoot
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {b : Bool} {x : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [.int b.toUInt8.toUInt32, .int x.toUInt32]
        initialMemory entryLocals entryTemps entryMemory) :
    Nonempty
      (LocatedRoot checked runtime projectionIds directContext
        lowered continuation entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
        (boolByteEntryState b x) code (placement continuation) (some lexicalRoot)) :=
  (rootEnvironment projectionIds continuation entry).toLocatedEntry
    (outerMemory := entryMemory) rfl
    (baseContext := resolved.context JoinLit.runtime)
    (declaration := internalDeclaration)
    rfl requireFunction_eq (by decide) value_eq definition_eq
    (functionSectionCertificate.functionParametersCNamesReady
      declaration_mem)
    (functionSectionCertificate.boxedEntryParametersReady declaration_mem)
    (functionSectionCertificate.codeGeneratedLabelsUnique declaration_mem
      value_eq)
    LP64ClightContext.sourceIdentifiersInjective
    (functionSectionCertificate.codeCNamesReady declaration_mem value_eq)
    (functionSectionCertificate.codeJoinResolutionReady declaration_mem
      value_eq)
    (functionSectionCertificate.codeJumpTypesReady declaration_mem value_eq)
    selfCallsReady
    ⟨partialApplicationsReady runtime⟩
    (functionSectionCertificate.codeObjectRepresentationsReady
      declaration_mem value_eq)
    (functionSectionCertificate.codeScalarBoxingReady declaration_mem
      value_eq)
    (functionSectionCertificate.codeReturnTypesReady declaration_mem
      value_eq)
    (PartialApplicationLocalReadiness.Environment.empty
      ⟨partialApplicationLocalsReady⟩)

/-! ## The located recursive body simulation -/

/--
The step of a `let` of a byte literal in `joinLit`'s body: `LocatedRecursiveWith.scalarLet` in the
complete-program environment of `internalDeclaration`.
-/
theorem literalLetRecursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {root : Option LexicalRoot}
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    {index : Nat} {binderName : Name} {value : UInt8} {next : Code .impure}
    (nextRecursive :
      LocatedRecursive checked runtime primitives projectionIds directContext
        lowered functionContinuation executionContinuation targetLocals
        rootAllocation sourceJoins sourceResult next [] root) :
    LocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult (.let (literalLet index binderName value) next)
      [] root :=
  LocatedRecursiveWith.scalarLet (frame := none) (invariant := none)
    (certified := programCertificate)
    (functionDeclaration := internalDeclaration) ⟨rfl⟩ literalRefinement rfl
    (.uint8 value) trivial nextRecursive

/-- The two-way `if`s of `joinLit`'s body compare the byte tag with the literal tags of `Bool`
in the LP64 target of `programCertificate`. -/
codegen_certificate compatibility (declaration := internalDeclaration)

codegen_certificate localType (name := test_localType)
    (fvar := uniqFVarId 5) (type := ImpureType.uint8)

/--
**The join body of `joinLit`**, at the unanchored root and the empty Clight tail, under every
continuation: the literal `_x.5 := 0`, the call `_x.6 := UInt8.decEq _y.4 _x.5` of the
modeled extern, and the `cases` on `_x.6` that returns `_y.4` or binds and returns
`_x.7 := 1`.
-/
theorem joinBodyRecursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceJoins : JoinEnv}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    LocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      sourceJoins sourceResult joinTarget.value :=
  literalLetRecursive literalRefinement
    (decEqLetRecursive primitives_call
      (LocatedRecursiveWith.scalarTwoConstructor (frame := none) (invariant := none)
        compatibility test_localType
        (by
          intro alternative member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl <;> kernel_rfl)
        (by
          intro alternative member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact LocatedRecursiveWith.returnLocal (frame := none) (invariant := none)
              (fvarId := uniqFVarId 3) trivial
          · exact
              literalLetRecursive literalRefinement
                (LocatedRecursiveWith.returnLocal (frame := none) (invariant := none) trivial))))

/-- The join environment of the continuation binds only `joinTarget`. -/
theorem joinTarget_of_lookup {declaration : FunDecl .impure}
    (lookup : (JoinEnv.empty.insert joinTarget) (uniqFVarId 7) = some declaration) :
    declaration = joinTarget := by
  have sameJoin : (uniqFVarId 7 == joinTarget.fvarId) = true := beq_self_eq_true (uniqFVarId 7)
  simp only [JoinEnv.insert, sameJoin, ite_true, Option.some.injEq] at lookup
  exact lookup.symm

theorem joinTarget_emitJoinPoints :
    Direct.emitJoinPoints directContext joinTarget.value = .ok [] := by
  kernel_rfl

/--
The jump of `joinLit`'s continuation to `joinTarget`, at the root `lexicalRoot` and every Clight
tail: `JoinLit.jumpRecursive` at the join body simulation `joinBodyRecursive`.
-/
theorem jumpJoinRecursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {arguments : Array (Arg .impure)}
    {clightTail : List Clight.Statement}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    LocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      (JoinEnv.empty.insert joinTarget) sourceResult (.jmp (uniqFVarId 7) arguments)
      clightTail (some lexicalRoot) :=
  jumpRecursive
    (fun {_} lookup => by
      rw [joinTarget_of_lookup lookup]
      exact joinTarget_emitJoinPoints)
    (fun {_} lookup {_} _ => by
      rw [joinTarget_of_lookup lookup]
      exact joinBodyRecursive primitives_call literalRefinement)

/--
**The body of `joinLit`**, at the root `lexicalRoot` and every Clight tail: the join point
`joinTarget` (`joinPointRecursive`), then the `cases` on `b` before that tail
(`LocatedRecursiveWith.scalarTwoConstructor`), whose arms jump to `joinTarget` with `x` or bind
`_x.8 := 3` and jump with it.
-/
theorem recursive
    {runtime : Concrete.Runtime.Interface}
    {primitives : LeanCodegen.Runtime.Primitives}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    {functionContinuation executionContinuation :
      ClightSemantics.Continuation (clightModel checked runtime)}
    {targetLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {rootAllocation : BlockAllocation}
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    {clightTail : List Clight.Statement}
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64) :
    LocatedRecursive checked runtime primitives projectionIds directContext
      lowered functionContinuation executionContinuation targetLocals rootAllocation
      JoinEnv.empty sourceResult code clightTail (some lexicalRoot) :=
  LocatedEntryRelation.joinPointRecursive
    (LocatedRecursiveWith.scalarTwoConstructor (frame := none) (invariant := none)
      compatibility b_localType
      (by
        intro alternative member
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl <;> kernel_rfl)
      (by
        intro alternative member
        rw [← ClightSemantics.Continuation.callContinuation_afterSourceSeq clightTail
          executionContinuation]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact jumpJoinRecursive primitives_call literalRefinement
        · exact
            literalLetRecursive literalRefinement
              (jumpJoinRecursive primitives_call literalRefinement)))

/-! ## The closed theorem -/

/--
The exact body certificate of `joinLit`'s generated function at its entry locals and memory,
for every source execution of its body from the entry state.
-/
theorem bodyCertificate
    {runtime : Concrete.Runtime.Interface}
    (primitives : LeanCodegen.Runtime.Primitives)
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {b : Bool} {x : UInt8}
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function
        [.int b.toUInt8.toUInt32, .int x.toUInt32]
        initialMemory entryLocals entryTemps entryMemory)
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (boolByteEntryState b x) code sourceResult) :
    Nonempty
      (BodyCertificate
        (ResultRelation checked runtime primitives projectionIds
          continuation.callContinuation entryLocals
          (BlockAllocation.entry entryMemory.nextBlock))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry checked runtime)
        lowered continuation entryLocals entryTemps entryMemory JoinEnv.empty
        (boolByteEntryState b x) code sourceResult (placement continuation)) := by
  obtain ⟨root⟩ := locatedRoot projectionIds continuation entry
  exact
    root.body_of_locatedJoins fun located =>
      recursive primitives_call literalRefinement located
        (entryState_typed b x) (BlockAllocation.Extends.refl _) sourceExecution

/--
**The generated C function of `joinLit` refines its impure LCNF body, through its join point
and the call of the modeled extern `UInt8.decEq`.**

`lowered.function` is the Clight function that the complete program `checked`, assembled from
the C file Lean emits for `joinLit`, defines at `identifier`. Its body declares the join point
`_jp.3` and jumps to its label from both arms of the `if` on `b`; the join body calls the
header's `lean_uint8_dec_eq`. For every runtime interface, every primitive set whose calls are
the modeled externs (`Source.Model.prim`) and each of whose literal steps is a step of the
concrete literal relation (`LiteralRefinement`), every `b : Bool` and `x : UInt8`, memory and
continuation, and every source execution of the body from the entry state binding the
parameters to `b.toUInt8` and `x`, the call of that function on the 32-bit integers of
`b.toUInt8` and `x` in the concrete Clight model `clightModel checked runtime` takes Clight1
steps to a state related to the same source result by `ResultRelation`.
-/
theorem execution
    (runtime : Concrete.Runtime.Interface)
    (primitives : LeanCodegen.Runtime.Primitives)
    (primitives_call : primitives.call = Source.Model.prim)
    (literalRefinement :
      LeanCodegen.Runtime.LiteralRefinement primitives RuntimeLimits.lean64)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (b : Bool) (x : UInt8)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (boolByteEntryState b x) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal lowered.function)
            [.int b.toUInt8.toUInt32, .int x.toUInt32] continuation
            initialMemory)
          traces targetState ∧
        ResultRelation checked runtime primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  BodyCertificate.exists_steps
    (Laws.functionEntry_nonempty checked runtime lowered.function
        [.int b.toUInt8.toUInt32, .int x.toUInt32] initialMemory namesNodup
        (by
          rw [lowered_parameters]
          intro parameter member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl <;> exact .int _ _ _)
        (by rw [lowered_parameters]; rfl))
    (fun entry =>
      ⟨_, bodyCertificate primitives primitives_call literalRefinement projectionIds
          continuation entry sourceExecution⟩)
    rfl

/-! ## The returned byte -/

/--
The join body of `joinLit` from a state binding `_y.4` to a byte `y`, under `primitives`:
it returns `if y == 0 then 1 else y`.
-/
theorem joinBody_exec {joins : JoinEnv} {state : LeanCodegen.Runtime.State} {y : UInt8}
    (read : state.read (uniqFVarId 3) = some (.scalar (.uint8 y))) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model primitives) joins state joinTarget.value
        (.returned (.scalar (.uint8 (if y == 0 then 1 else y))) finalState) := by
  by_cases zero : y = 0
  · subst zero
    exact
      ⟨_, .letStep (.literal .uint8)
        (.letStep
          (.fullApply
            (.cons
              (.fvar (by
                simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                  LeanCodegen.Runtime.State.read, literalLet] at read ⊢
                exact read))
              (.cons
                (.fvar (by
                  simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                    LeanCodegen.Runtime.State.read, literalLet]))
                .nil))
            (.row (arguments := [.scalar (.uint8 0), .scalar (.uint8 0)])
              (r := Source.Model.boolVal true) rfl))
          (.cases
            (discr := Source.Model.boolVal true) (tag := 1)
            (body := .let (literalLet 6 (.num `_x 7) 1) (.return (uniqFVarId 6)))
            (by
              simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                LeanCodegen.Runtime.State.read, Cases.discr, testLet])
            rfl rfl
            (.letStep (.literal .uint8)
              (.return (by
                simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                  LeanCodegen.Runtime.State.read, literalLet])))))⟩
  · have call :
        Source.Model.Prim ``UInt8.decEq [.scalar (.uint8 y), .scalar (.uint8 0)]
          (((LeanCodegen.Runtime.model primitives).write state (uniqFVarId 4)
            (.scalar (.uint8 0))))
          (((LeanCodegen.Runtime.model primitives).write state (uniqFVarId 4)
            (.scalar (.uint8 0))))
          (Source.Model.boolVal false) :=
      .row (by rw [← decide_eq_false zero]; rfl)
    have value_eq : (if y == 0 then 1 else y) = y := by simp [zero]
    rw [value_eq]
    exact
      ⟨_, .letStep (.literal .uint8)
        (.letStep
          (.fullApply
            (.cons
              (.fvar (by
                simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                  LeanCodegen.Runtime.State.read] at read ⊢
                exact read))
              (.cons
                (.fvar (by
                  simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                    LeanCodegen.Runtime.State.read, literalLet]))
                .nil))
            call)
          (.cases
            (discr := Source.Model.boolVal false) (tag := 0)
            (body := .return (uniqFVarId 3))
            (by
              simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                LeanCodegen.Runtime.State.read, Cases.discr, testLet])
            rfl rfl
            (.return (by
              simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                LeanCodegen.Runtime.State.read, testLet] at read ⊢
              exact read))))⟩

/-- The join environment of `continuation` maps `_jp.3` to `joinTarget`. -/
theorem joinTarget_lookup : (JoinEnv.empty.insert joinTarget) (uniqFVarId 7) = some joinTarget := by
  have sameJoin : (uniqFVarId 7 == joinTarget.fvarId) = true := beq_self_eq_true (uniqFVarId 7)
  simp only [JoinEnv.insert, sameJoin, ite_true]

/-- The run of `joinLit`'s body from the entry state under `primitives`: it returns the byte
`joinLit b x`. -/
theorem sourceExecution (b : Bool) (x : UInt8) :
    ∃ finalState,
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty (boolByteEntryState b x) code
        (.returned (.scalar (.uint8 (joinLit b x))) finalState) := by
  cases b with
  | false =>
      obtain ⟨finalState, body⟩ :=
        joinBody_exec (joins := JoinEnv.empty.insert joinTarget) (y := x)
          (state :=
            (LeanCodegen.Runtime.model primitives).write (boolByteEntryState false x) (uniqFVarId 3)
              (.scalar (.uint8 x)))
          (by
            simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
              LeanCodegen.Runtime.State.read])
      exact
        ⟨finalState, .joinPoint
          (.cases
            (discr := (.scalar (.uint8 (Bool.toUInt8 false)) : LeanCodegen.Runtime.Value)) (tag := 0)
            (body := .jmp (uniqFVarId 7) #[.fvar (uniqFVarId 2)])
            (by
              simp [-uniqFVarId, LeanCodegen.Runtime.model, Cases.discr, boolByteEntryState_read_b])
            rfl rfl
            (.jump joinTarget_lookup
              (.cons
                (.fvar (by simp [-uniqFVarId, LeanCodegen.Runtime.model,
                  boolByteEntryState_read_x])) .nil)
              rfl body))⟩
  | true =>
      obtain ⟨finalState, body⟩ :=
        joinBody_exec (joins := JoinEnv.empty.insert joinTarget) (y := 3)
          (state :=
            (LeanCodegen.Runtime.model primitives).write
              ((LeanCodegen.Runtime.model primitives).write (boolByteEntryState true x)
                (uniqFVarId 8) (.scalar (.uint8 3)))
              (uniqFVarId 3) (.scalar (.uint8 3)))
          (by
            simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
              LeanCodegen.Runtime.State.read])
      exact
        ⟨finalState, .joinPoint
          (.cases
            (discr := (.scalar (.uint8 (Bool.toUInt8 true)) : LeanCodegen.Runtime.Value)) (tag := 1)
            (body :=
              .let (literalLet 8 (.num `_x 8) 3) (.jmp (uniqFVarId 7) #[.fvar (uniqFVarId 8)]))
            (by
              simp [-uniqFVarId, LeanCodegen.Runtime.model, Cases.discr, boolByteEntryState_read_b])
            rfl rfl
            (.letStep (.literal .uint8)
              (.jump joinTarget_lookup
                (.cons
                  (.fvar (by
                    simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
                      LeanCodegen.Runtime.State.read, literalLet]))
                  .nil)
                rfl body)))⟩

/--
**The call of `joinLit`'s generated C function returns `joinLit b x`.**

For every `b : Bool` and `x : UInt8`, `Returns` at the bytes `b.toUInt8` and `x` and the
result byte `joinLit b x`: for every runtime interface, memory and continuation, the call of
`lowered.function` on the 32-bit integers of `b.toUInt8` and `x` in the concrete Clight model
`clightModel checked runtime`, which jumps to the join point and runs the header's
`lean_uint8_dec_eq`, returns the 32-bit integer of the byte `joinLit b x`.
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns (b : Bool) (x : UInt8) :
    Returns checked lowered.function [.uint8 b.toUInt8, .uint8 x] (.uint8 (joinLit b x)) := by
  intro runtime initialMemory continuation
  obtain ⟨_, sourceRun⟩ := sourceExecution b x
  exact Source.returns_of_source ⟨_, _, sourceRun, rfl⟩ fun projectionIds _ run =>
    execution runtime primitives primitives_call (fun _ _ _ _ literal => literal)
      projectionIds b x initialMemory continuation run

end

end LeanCodegen.EndToEnd.JoinLit
