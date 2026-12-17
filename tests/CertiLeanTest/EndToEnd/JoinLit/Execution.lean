/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import CertiLeanTest.EndToEnd.JoinLit.Call
import CertiLeanTest.EndToEnd.JoinLit.Jump
import CertiLean.Simulation.Entry.Ordinary
import CertiLean.EndToEnd.ParameterEntry
import CertiLean.Tactic.CodeReady
import CertiLean.EndToEnd.Closing.Object
import CertiLean.Simulation.Concrete.Reads.Entry

/-!
# The emitted function of `joinLit` and its join point

The body of `joinLit` declares the join point `_jp.3`, whose body compares its parameter `_y.4`
with `0` by `UInt8.decEq` and returns `1` or `_y.4`, and then jumps to it from both arms of a
`cases` on `b`, with `x` or with the literal `3`. This module states the facts about that body
and its lowering at the entry of `joinLit`'s Clight function: the root runtime invariant, anchored
at `lexicalRoot` (`AllocationRootRuntimeInvariant.ofFunctionEntryAt`), the exact located root
`locatedRoot`, and the join environment of the continuation (`joinTarget_of_lookup`,
`joinTarget_emitJoinPoints`). The result of the call, `joinLit b x` for every Boolean `b` and byte
`x` at every runtime interface, is `returns` in `EndToEnd.JoinLit.Certified`, from
`certilean joinLit`.
-/

namespace CertiLean.EndToEnd.JoinLit

open Lean
open Lean.Compiler.LCNF
open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.CompCert.V318.Concrete.Runtime
open CertiLean.EmitC
open CertiLean.EmitC.SemanticBridge (fvarId_eq_of_name_eq)
open CertiLean.EmitC.SemanticBridge
open CertiLean.EmitC.Simulation

noncomputable section

/-! ## The function entry -/

-- The Clight type `uint8_t` of the parameters and locals of `joinLit`.
export CertiLean.EmitC.ScalarClight (uint8Type)

/-- The checked lowering binding of the parameter `b`. -/
certilean_certificate parameterBinding (name := bBinding) (sourceName := "v_b_1_")

/-- The checked lowering binding of the parameter `x`. -/
certilean_certificate parameterBinding (name := xBinding) (sourceName := "v_x_2_")

certilean_certificate lowered_parameters
    (parameters := [(LP64ClightContext.sourceIdentifier "v_b_1_", uint8Type),
      (LP64ClightContext.sourceIdentifier "v_x_2_", uint8Type)])

theorem startState_locals : startState.locals = [xBinding, bBinding] := by
  kernel_rfl

certilean_certificate namesNodup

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
  simp [-uniqFVarId, boolByteEntryState, CertiLean.Runtime.State.write,
    CertiLean.Runtime.State.read, CertiLean.Runtime.State.empty,
    notB, notX]

certilean_certificate localType (name := b_localType)
    (fvar := uniqFVarId 1) (type := ImpureType.uint8)

certilean_certificate localType (name := x_localType)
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

certilean_certificate globalsCovered (information := decEqInformation)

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
noncomputable def parameterReads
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
      exact AllocationCapturedLocalRead.ofOrigin bOrigin bLocal
        { representation := .uint8 b.toUInt8, allocated := trivial }
        (fun surface => by cases surface) (.lvalue (.local bLocal) bStored)
    else if sameX : fvarId.name = (uniqFVarId 2).name then by
      cases fvarId_eq_of_name_eq sameX
      rw [boolByteEntryState_read_x] at sourceRead
      cases sourceRead
      exact AllocationCapturedLocalRead.ofOrigin xOrigin xLocal
        { representation := .uint8 x, allocated := trivial }
        (fun surface => by cases surface) (.lvalue (.local xLocal) xStored)
    else
      absurd sourceRead (by
        rw [entryState_read_none sameB sameX]
        simp)

/-- The source identifiers of the lowering state at `_start` agree. -/
certilean_certificate startState_identifiers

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
certilean_certificate selfCallsReady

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
          localNamesInjective_forDeclaration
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

certilean_certificate requireFunction_eq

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

/-- The two-way `if`s of `joinLit`'s body compare the byte tag with the literal tags of `Bool`
in the LP64 target of `programCertificate`. -/
certilean_certificate compatibility (declaration := internalDeclaration)

certilean_certificate localType (name := test_localType)
    (fvar := uniqFVarId 5) (type := ImpureType.uint8)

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

end

end CertiLean.EndToEnd.JoinLit
