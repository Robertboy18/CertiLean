/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Data.Body
import LeanCodegen.Simulation.Entry.Ordinary
import LeanCodegen.EndToEnd.MkPair32.Setters
import LeanCodegen.EndToEnd.ObjectArgument
import LeanCodegen.EndToEnd.Dispatcher
import LeanCodegen.EndToEnd.ParameterEntry

/-!
# End to end: a constructor with a scalar field

`mkPair32 : Nat → Nat → UInt32 → Pair32` is `fun x y z => ⟨x, y, z⟩`. Lean
4.35 compiles it to the impure LCNF body
`let _x.4 := ctor_0.0.4[Pair32.mk] x.1 y.2; sset _x.4[2, 0] := z.3; return _x.4`,
and Lean's C emitter turns the one-declaration call
`emitCForDecls Source #[mkPair32]` into the C file `output`, whose function
allocates the constructor with `lean_alloc_ctor(0, 2, 4)`, stores the two
object fields with `lean_ctor_set`, stores `z` into the scalar area with
`lean_ctor_set_uint32(v___x_4_, sizeof(void*)*2, v_z_3_)` and returns the
object (`EndToEnd.MkPair32.Source` checks the LCNF and the C against the real
compiler and emitter while it is built). `EndToEnd.MkPair32.Certificate`
lowers that file, with the runtime header `DataSetterRuntimeHeaderClight.build`,
which defines `lean_ctor_set_uint32` by its Clight1 body, to the CompCert
program `checked`.

`execution` is the closed theorem: for every runtime interface that includes
the five data runtime layers (`DataRuntimeIncludes`), every primitive set
whose literal, box and unbox steps are concrete steps and whose byte order is
little-endian, all natural numbers `a` and `b` below the small-`Nat` bound,
every `z : UInt32`, and every source execution of the body from the entry
state binding the parameters to `a`, `b` and `z`, the Clight function that
`checked` defines for `mkPair32`, called with `lean_box(a)`, `lean_box(b)` and
the 32-bit integer `z` from any memory and continuation, runs to a state
related to the same source result by `ScalarResultRelation`
(`ResultRelation` with the scalar areas of the returned heap
read back from the final memory). `returns` reads off the concrete conclusion
under `DataRuntime base checked projectionIds`: the call returns a pointer to
the start of a valid block whose `m_rc` word reads `1`, whose header word
reads `0x00020020` (`m_tag` 0, `m_other` 2, `m_cs_sz` 32), whose packed
header tag reads `0`, whose object fields `0` and `1` hold `lean_box(a)` and
`lean_box(b)`, and whose unsigned bytes `8 + 8 * 2 + i` for `i < 4` are the
little-endian bytes `zBytes z` of `z`.

The proof certifies the body by `DataLineReady … true` (`dataLineReady`): a
constructor with no `size_t` field and four scalar bytes, followed by a chain
of one scalar setter whose store offset `8 + 8 * 2 + 0` is aligned for
`uint32_t`, then a `return`, and attaches the resulting simulation to the
emitted function with `LocatedRoot.scalarBody_of_dataLine`;
the setter call runs the Clight1 body of `lean_ctor_set_uint32` in `checked`
(`DataLineHeader.ofSetterBuild` with `Setters.emittedProgram`). The
entry heap is empty, so the entry memory relates its scalar areas
(`EmbeddedConstructorScalarHeapRelation.empty`).

Kept while `lake exe certify` proves `mkPair32` only at claim level (1)
(`mkPair32.codegen.refines`, fragment `line`): this module is the sole
evidence for the readback of a constructor's scalar field.
-/

namespace LeanCodegen.EndToEnd.MkPair32

open Lean
open Lean.Compiler.LCNF
open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Laws
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC
open LeanCodegen.EmitC.SemanticBridge
open LeanCodegen.EmitC.Simulation
open LeanCodegen.EmitC.RuntimeRefinement

/-- The internalized parameter `x`. -/
abbrev xParameter : Param .impure := objectParameter (uniqFVarId 1) (.num `x 1)

/-- The internalized parameter `y`. -/
abbrev yParameter : Param .impure := objectParameter (uniqFVarId 2) (.num `y 2)

/-- The internalized parameter `z`. -/
abbrev zParameter : Param .impure := scalarParameter (.num `z 3)

/-- The internalized parameters, in order. -/
abbrev parameterList : List (Param .impure) :=
  [xParameter, yParameter, zParameter]

/-- The internalized `let` of `Pair32.mk x.1 y.2`. -/
abbrev ctorLet : LetDecl .impure := ctorDecl (.num `_x 4)

/-- The impure LCNF body of `mkPair32`. -/
abbrev code : Code .impure :=
  .let ctorLet (.sset (uniqFVarId 4) 2 0 (uniqFVarId 3) uint32 (.return (uniqFVarId 4)))

codegen_certificate value_eq

codegen_certificate declaration_mem

/-- The emitter context inside `mkPair32`. -/
abbrev directContext : Direct.Context :=
  FunctionContext.forDeclaration (resolved.context runtime)
    internalDeclaration

/-- The C name of the parameter `y`. -/
def yName : String := "v_y_2_"

/-- The C name of the parameter `z`. -/
def zName : String := "v_z_3_"

/-- The C name of the constructor local. -/
def resultName : String := "v___x_4_"

-- The Clight type `uint32_t`.
export LeanCodegen.EmitC.ScalarClight (uint32Type)

/-- The checked lowering binding of the parameter `x`. -/
def xBinding : ToClight.LocalBinding where
  sourceName := "v_x_1_"
  identifier := LP64ClightContext.sourceIdentifier "v_x_1_"
  type := objectType
  kind := .variable

/-- The checked lowering binding of the parameter `y`. -/
def yBinding : ToClight.LocalBinding where
  sourceName := yName
  identifier := LP64ClightContext.sourceIdentifier yName
  type := objectType
  kind := .variable

/-- The checked lowering binding of the parameter `z`. -/
def zBinding : ToClight.LocalBinding where
  sourceName := zName
  identifier := LP64ClightContext.sourceIdentifier zName
  type := uint32Type
  kind := .variable

/-! ## The emitted placement -/

/-- The lowering of the parameter list from an empty string table. -/
def parameterLowering :
    List (Clight.Ident × Clight.CType) × ToClight.State :=
  okValue
    ((definition.parameters.mapM (ToClight.addParameter clightContext)).run
      { stringTable := {} })
    (by decide +kernel)

/-- The lowering state at `_start`: the parameters are the only locals. -/
abbrev startState : ToClight.State := parameterLowering.2

theorem startState_locals :
    startState.locals = [zBinding, yBinding, xBinding] := by
  kernel_rfl

/-- The Surface-C body the emitter produces for `mkPair32`. -/
def body : Surface.Statement :=
  okValue (Direct.emitCode directContext code) (by decide +kernel)

/-- The checked Clight lowering of the body at `_start`. -/
def bodyLowering : List Clight.Statement × ToClight.State :=
  okValue ((ToClight.lowerStatements clightContext [body]).run startState)
    (by decide +kernel)

/--
The emitted placement of `mkPair32`'s body inside its lowered C function:
nothing precedes `_start`, as the parameters are ordinary C parameters and
the local declaration belongs to the body.
-/
def placement
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    EmittedFunctionStartPlacement directContext code clightContext lowered
      continuation where
  definition := definition
  stringTable := {}
  parameters := parameterLowering.1
  parameterState := startState
  bodyInitialLoweringState := startState
  bodyFinalLoweringState := bodyLowering.2
  surfaceOuterBefore := []
  body := body
  entryName := "_start"
  entryLabel := LP64ClightContext.sourceIdentifier "_start"
  clightOuterBefore := []
  bodyStatements := bodyLowering.1
  bodyEmission := eq_okValue _ _
  definitionBody := by kernel_rfl
  parametersLowering := eq_okValue _ _
  entryIdentifier := rfl
  outerBeforeLowering := by
    rw [ToClight.lowerStatements]
    rfl
  bodyLowering := eq_okValue _ _
  functionLowering := lowered_eq
  outerLabelsAbsent := by
    intro statement member
    simp at member

/-! ## Facts about the lowered function -/

theorem lowered_parameters :
    lowered.function.parameters =
      [(LP64ClightContext.sourceIdentifier "v_x_1_", objectType),
        (LP64ClightContext.sourceIdentifier yName, objectType),
        (LP64ClightContext.sourceIdentifier zName, uint32Type)] := by
  kernel_rfl

theorem lowered_variables :
    lowered.function.variables =
      [(LP64ClightContext.sourceIdentifier resultName, objectType)] := by
  kernel_rfl

theorem directContext_localX :
    directContext.local (uniqFVarId 1) = .ok (.local "v_x_1_" (.pointer .leanObject)) := by
  kernel_rfl

theorem directContext_localY :
    directContext.local (uniqFVarId 2) = .ok (.local yName (.pointer .leanObject)) := by
  kernel_rfl

theorem directContext_localZ :
    directContext.local (uniqFVarId 3) = .ok (.local zName .uint32) := by
  kernel_rfl

codegen_certificate localType (name := directContext_localTypeX)
    (fvar := uniqFVarId 1) (type := tobj)

codegen_certificate localType (name := directContext_localTypeY)
    (fvar := uniqFVarId 2) (type := tobj)

codegen_certificate localType (name := directContext_localTypeZ)
    (fvar := uniqFVarId 3) (type := uint32)

/-! ## The function entry -/

/--
After `function_entry1`, the local block of each parameter holds its
argument.
-/
theorem entry_parameters
    {runtime : Concrete.Runtime.Interface}
    {xValue yValue : Value} {z : UInt32}
    (xCanonical : Scalar.CanonicalFor objectType xValue)
    (yCanonical : Scalar.CanonicalFor objectType yValue)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function [xValue, yValue, .int z]
        initialMemory entryLocals entryTemps entryMemory) :
    (∃ block,
      entryLocals xBinding.identifier = some (block, xBinding.type) ∧
        Memory.dereference objectType entryMemory block Offset.zero .full
          xValue) ∧
    (∃ block,
      entryLocals yBinding.identifier = some (block, yBinding.type) ∧
        Memory.dereference objectType entryMemory block Offset.zero .full
          yValue) ∧
    (∃ block,
      entryLocals zBinding.identifier = some (block, zBinding.type) ∧
        Memory.dereference uint32Type entryMemory block Offset.zero .full
          (.int z)) := by
  have injective : entryLocals.BlocksInjective :=
    Laws.functionEntryLocalBlocksInjective checked runtime entry
  have distinct :
      ∀ {leftName rightName : String}
        {leftBlock rightBlock : Block} {leftType rightType : Clight.CType},
        leftName ≠ rightName →
        entryLocals (LP64ClightContext.sourceIdentifier leftName) =
          some (leftBlock, leftType) →
        entryLocals (LP64ClightContext.sourceIdentifier rightName) =
          some (rightBlock, rightType) →
        leftBlock ≠ rightBlock := by
    intro leftName rightName leftBlock rightBlock leftType rightType
      different leftLookup rightLookup same
    exact different
      (sourceIdentifier_eq_iff.mp (injective leftLookup rightLookup same))
  cases entry with
  | intro allocatedMemory namesNodup allocation parameters temporaries =>
      rw [lowered_parameters] at parameters
      cases parameters with
      | cons memory xIdentifier xType rest xArgument values xBlock
          xMemory xFinal xLookup xAssignment xTail =>
      cases xTail with
      | cons _ yIdentifier yType rest yArgument values yBlock yMemory yFinal
          yLookup yAssignment yTail =>
      cases yTail with
      | cons _ zIdentifier zType rest zArgument values zBlock zMemory zFinal
          zLookup zAssignment zTail =>
      cases zTail
      have xY : xBlock ≠ yBlock := distinct (by decide) xLookup yLookup
      have xZ : xBlock ≠ zBlock := distinct (by decide) xLookup zLookup
      have yZ : yBlock ≠ zBlock := distinct (by decide) yLookup zLookup
      have xStored :
          Memory.dereference objectType _ xBlock Offset.zero .full xValue :=
        Memory.assign_readback_of_canonical (chunk := .int64) rfl
          xCanonical xAssignment
      have yStored :
          Memory.dereference objectType _ yBlock Offset.zero .full yValue :=
        Memory.assign_readback_of_canonical (chunk := .int64) rfl
          yCanonical yAssignment
      have zStored :
          Memory.dereference uint32Type _ zBlock Offset.zero .full (.int z) :=
        Memory.assign_readback_of_canonical (chunk := .int32) rfl
          (by simp [Scalar.CanonicalFor, uint32Type]) zAssignment
      refine ⟨⟨xBlock, xLookup, ?_⟩, ⟨yBlock, yLookup, ?_⟩,
        ⟨zBlock, zLookup, zStored⟩⟩
      · exact
          Memory.assign_preserves_other_dereference xZ.symm zAssignment
            (Memory.assign_preserves_other_dereference xY.symm yAssignment
              xStored)
      · exact
          Memory.assign_preserves_other_dereference yZ.symm zAssignment
            yStored

/-! ## The source entry state -/

/--
The source state at entry: the parameters hold the tagged `a` and `b` and
the scalar `z`, the heap is empty.
-/
def entryState (a b : Nat) (z : UInt32) : LeanCodegen.Runtime.State :=
  ((LeanCodegen.Runtime.State.empty.write (uniqFVarId 1) (.tagged a)).write (uniqFVarId 2)
    (.tagged b)).write (uniqFVarId 3) (.scalar (.uint32 z))

theorem entryState_read_x {a b : Nat} {z : UInt32} :
    (entryState a b z).read (uniqFVarId 1) = some (.tagged a) := by
  simp [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read]

theorem entryState_read_y {a b : Nat} {z : UInt32} :
    (entryState a b z).read (uniqFVarId 2) = some (.tagged b) := by
  simp [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read]

theorem entryState_read_z {a b : Nat} {z : UInt32} :
    (entryState a b z).read (uniqFVarId 3) = some (.scalar (.uint32 z)) := by
  simp [entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read]

/-- The entry state binds no local other than the three parameters. -/
theorem entryState_read_none {a b : Nat} {z : UInt32} {fvarId : FVarId}
    (notX : fvarId.name ≠ (uniqFVarId 1).name) (notY : fvarId.name ≠ (uniqFVarId 2).name)
    (notZ : fvarId.name ≠ (uniqFVarId 3).name) :
    (entryState a b z).read fvarId = none := by
  simp [-uniqFVarId, entryState, LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.read, LeanCodegen.Runtime.State.empty,
    notX, notY, notZ]

/-- The entry state is typed by the compiler context. -/
theorem entryState_typed (a b : Nat) (z : UInt32) :
    SourceStateTyped directContext (entryState a b z) := by
  intro localId sourceValue read
  by_cases sameX : localId.name = (uniqFVarId 1).name
  · cases fvarId_eq_of_name_eq sameX
    rw [entryState_read_x] at read
    cases read
    exact ⟨tobj, directContext_localTypeX, .tagged a tobj tobj_emission⟩
  by_cases sameY : localId.name = (uniqFVarId 2).name
  · cases fvarId_eq_of_name_eq sameY
    rw [entryState_read_y] at read
    cases read
    exact ⟨tobj, directContext_localTypeY, .tagged b tobj tobj_emission⟩
  by_cases sameZ : localId.name = (uniqFVarId 3).name
  · cases fvarId_eq_of_name_eq sameZ
    rw [entryState_read_z] at read
    cases read
    exact ⟨uint32, directContext_localTypeZ, .scalar (.uint32 z)⟩
  rw [entryState_read_none sameX sameY sameZ] at read
  cases read

/-! ## The root invariant at the function entry -/

theorem xLookup :
    ToClight.findLocal? "v_x_1_" startState.locals = some xBinding := by
  rw [startState_locals]
  simp [ToClight.findLocal?, xBinding, yBinding, zBinding, yName,
    zName]

theorem yLookup :
    ToClight.findLocal? yName startState.locals = some yBinding := by
  rw [startState_locals]
  simp [ToClight.findLocal?, yBinding, zBinding, yName, zName]

theorem zLookup :
    ToClight.findLocal? zName startState.locals = some zBinding := by
  rw [startState_locals]
  simp [ToClight.findLocal?, zBinding]

theorem objectTranslation :
    ToClight.ofType LP64ClightContext.context (.pointer .leanObject) =
      .ok xBinding.type := by
  kernel_rfl

theorem uint32Translation :
    ToClight.ofType LP64ClightContext.context .uint32 =
      .ok zBinding.type := by
  kernel_rfl

/-- The checked binding of the parameter `x` at `_start`. -/
def xOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      startState xParameter.fvarId where
  sourceName := "v_x_1_"
  sourceSurfaceType := .pointer .leanObject
  binding := xBinding
  localEmission := directContext_localX
  bindingLookup := xLookup
  typeTranslation := objectTranslation
  variableKind := rfl

/-- The checked binding of the parameter `y` at `_start`. -/
def yOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      startState yParameter.fvarId where
  sourceName := yName
  sourceSurfaceType := .pointer .leanObject
  binding := yBinding
  localEmission := directContext_localY
  bindingLookup := yLookup
  typeTranslation := objectTranslation
  variableKind := rfl

/-- The checked binding of the parameter `z` at `_start`. -/
def zOrigin :
    LocalBindingOrigin directContext LP64ClightContext.context
      startState zParameter.fvarId where
  sourceName := zName
  sourceSurfaceType := .uint32
  binding := zBinding
  localEmission := directContext_localZ
  bindingLookup := zLookup
  typeTranslation := uint32Translation
  variableKind := rfl

/-- A 64-bit word is a casted value of `lean_object *`. -/
theorem objectType_casted {runtime : Concrete.Runtime.Interface}
    (word : UInt64) :
    ClightSemantics.CastedValue (clightModel checked runtime) objectType
      (.long word) := by
  intro memory
  rfl

/-- The source parameters are read from their generated locals at entry. -/
def parameterReads
    {runtime : Concrete.Runtime.Interface}
    {a b : Nat} (z : UInt32)
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    {entryMemory : Memory.State}
    (xBlock yBlock zBlock : Block)
    (xLocal : entryLocals xBinding.identifier = some (xBlock, xBinding.type))
    (xStored :
      Memory.dereference objectType entryMemory xBlock Offset.zero .full
        (.long (taggedWord a)))
    (yLocal : entryLocals yBinding.identifier = some (yBlock, yBinding.type))
    (yStored :
      Memory.dereference objectType entryMemory yBlock Offset.zero .full
        (.long (taggedWord b)))
    (zLocal : entryLocals zBinding.identifier = some (zBlock, zBinding.type))
    (zStored :
      Memory.dereference uint32Type entryMemory zBlock Offset.zero .full
        (.int z)) :
    ScopedCapturedReadBoundary checked runtime directContext
      (Scope.empty.addParams parameterList) startState entryLocals
      entryTemps (BlockAllocation.entry entryMemory.nextBlock) entryMemory
      (entryState a b z) where
  capture {fvarId} {sourceValue} _ sourceRead :=
    if sameX : fvarId.name = (uniqFVarId 1).name then by
      cases fvarId_eq_of_name_eq sameX
      rw [entryState_read_x] at sourceRead
      cases sourceRead
      exact {
        sourceName := "v_x_1_"
        sourceSurfaceType := .pointer .leanObject
        sourceBinding := xBinding
        readBlock := xBlock
        targetValue := .long (taggedWord a)
        argumentEmission := directContext_localX
        sourceBindingLookup := xLookup
        sourceTypeTranslation := objectTranslation
        sourceKind := rfl
        sourceLocalLookup := xLocal
        valueRelated := {
          representation := .tagged a aFits
          allocated := trivial }
        targetObjectCasted := fun _ => objectType_casted _
        evaluation := .lvalue (.local xLocal) xStored }
    else if sameY : fvarId.name = (uniqFVarId 2).name then by
      cases fvarId_eq_of_name_eq sameY
      rw [entryState_read_y] at sourceRead
      cases sourceRead
      exact {
        sourceName := yName
        sourceSurfaceType := .pointer .leanObject
        sourceBinding := yBinding
        readBlock := yBlock
        targetValue := .long (taggedWord b)
        argumentEmission := directContext_localY
        sourceBindingLookup := yLookup
        sourceTypeTranslation := objectTranslation
        sourceKind := rfl
        sourceLocalLookup := yLocal
        valueRelated := {
          representation := .tagged b bFits
          allocated := trivial }
        targetObjectCasted := fun _ => objectType_casted _
        evaluation := .lvalue (.local yLocal) yStored }
    else if sameZ : fvarId.name = (uniqFVarId 3).name then by
      cases fvarId_eq_of_name_eq sameZ
      rw [entryState_read_z] at sourceRead
      cases sourceRead
      exact {
        sourceName := zName
        sourceSurfaceType := .uint32
        sourceBinding := zBinding
        readBlock := zBlock
        targetValue := .int z
        argumentEmission := directContext_localZ
        sourceBindingLookup := zLookup
        sourceTypeTranslation := uint32Translation
        sourceKind := rfl
        sourceLocalLookup := zLocal
        valueRelated := {
          representation := .uint32 z
          allocated := trivial }
        targetObjectCasted := fun surface => by cases surface
        evaluation := .lvalue (.local zLocal) zStored }
    else
      absurd sourceRead (by
        rw [entryState_read_none sameX sameY sameZ]
        simp)

/--
The compiler readiness of the body: the constructor arguments and the stored
value are in scope, `Pair32.mk` fits the runtime limits, the constructor
local is fresh, and `UInt32` is a stored scalar type.
-/
theorem codeReady :
    CodeReady GlobalInfo.empty RuntimeLimits.lean64
      (Scope.empty.addParams parameterList) code := by
  refine .letDecl ?_ ?_ (.scalarSet ?_ ?_ ?_ (.return ?_))
  all_goals
    simp only [LetReady, CtorReady, ArgsReady, ArgReady, StoredScalarType,
      Every, Scope.Fresh, Scope.addParams, Scope.addParam,
      Scope.addVariable, Scope.empty, xParameter, yParameter, zParameter,
      objectParameter, scalarParameter, ctorLet, ctorDecl]
  all_goals
    first
    | decide
    | (simp [RuntimeLimits.lean64, pairInfo]; done)
    | (refine ⟨by simp, ?_⟩
       decide)

/-- The source identifiers of the lowering state at `_start` agree. -/
codegen_certificate startState_identifiers

/-- The C arguments of the call: `lean_box(a)`, `lean_box(b)` and `z`. -/
def arguments (a b : Nat) (z : UInt32) : List Value :=
  [.long (taggedWord a), .long (taggedWord b), .int z]

/-- The root runtime invariant of `mkPair32` at its function entry. -/
theorem rootInvariant
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {a b : Nat} {z : UInt32}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function (arguments a b z)
        initialMemory entryLocals entryTemps entryMemory) :
    AllocationRootRuntimeInvariant checked runtime projectionIds
      directContext lowered.function startState entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
      (entryState a b z) code := by
  obtain ⟨⟨xBlock, xLocal, xStored⟩, ⟨yBlock, yLocal, yStored⟩,
      ⟨zBlock, zLocal, zStored⟩⟩ :=
    entry_parameters (xValue := .long (taggedWord a))
      (yValue := .long (taggedWord b)) trivial trivial entry
  exact
    AllocationRootRuntimeInvariant.ofFunctionEntry parameterList
      (GeneratedFunctionStateRelation.ofEmptyHeap rfl rfl
        (Memory.functionEntry_localAllocationInvariant _ _ entry))
      GlobalInfo.empty (Readiness.ContextCoversGlobals.empty directContext) codeReady
      (.cons xOrigin (.cons yOrigin (.cons zOrigin .nil)))
      (parameterReads z aFits bFits xBlock yBlock zBlock xLocal xStored
        yLocal yStored zLocal zStored)
      { loweringIdentifiers := startState_identifiers
        localNamesInjective :=
          localNamesInjective_of_nodup (locals := resolved.internalized.locals) (fun _ => rfl)
            (by decide +kernel)
        localBlocksInjective :=
          Laws.functionEntryLocalBlocksInjective checked runtime entry
        functionAllocation :=
          ⟨allocator checked runtime, arguments a b z, initialMemory,
            entryTemps, entryMemory, entry⟩ }

/-- `mkPair32`'s generated root, entered with exactly the entry memory. -/
theorem rootEnvironment
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {a b : Nat} {z : UInt32}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function (arguments a b z)
        initialMemory entryLocals entryTemps entryMemory) :
    RootEnvironment checked runtime projectionIds
      directContext lowered continuation entryLocals entryTemps
      (BlockAllocation.entry entryMemory.nextBlock) JoinEnv.empty
      (entryState a b z) code (placement runtime continuation)
      (fun memory => memory = entryMemory) where
  entryInvariant _ atEntry := by
    subst atEntry
    exact rootInvariant projectionIds aFits bFits entry

codegen_certificate requireFunction_eq

/-- The body contains no self call. -/
theorem selfCallsReady :
    Readiness.CodeSelfCallsReady directContext.currentFunction
      directContext.currentParameters.toList code :=
  .letDecl trivial (.scalarSet .return)

/-- The body creates no partial application. -/
def partialApplicationsReady
    (runtime : Concrete.Runtime.Interface) :
    PartialApplicationReadiness.CodeReady
      (clightModel checked runtime) directContext LP64ClightContext.context
      code :=
  .letDecl () (.scalarSet .return)

/-- The body creates no partial application in the generated function. -/
def partialApplicationLocalsReady :
    PartialApplicationLocalReadiness.CodeReady directContext
      LP64ClightContext.context lowered.function code :=
  .letDecl () (.scalarSet .return)

/-- The exact located root of `mkPair32`'s generated body. -/
theorem locatedRoot
    {runtime : Concrete.Runtime.Interface}
    (projectionIds : ProjectionHeaderClight.Identifiers)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {a b : Nat} {z : UInt32}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function (arguments a b z)
        initialMemory entryLocals entryTemps entryMemory) :
    Nonempty
      (LocatedRoot checked runtime projectionIds directContext
        lowered continuation entryLocals entryTemps
        (BlockAllocation.entry entryMemory.nextBlock) entryMemory JoinEnv.empty
        (entryState a b z) code (placement runtime continuation)) :=
  (rootEnvironment projectionIds continuation aFits bFits entry).toLocatedEntry
    (outerMemory := entryMemory) rfl
    (baseContext := resolved.context MkPair32.runtime)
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

/--
The emitted function of `mkPair32`, with the emission and placement data from
which its separation from runtime helper names is derived.
-/
def functionNames
    (runtime : Concrete.Runtime.Interface)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime)) :
    OwnershipIncrementFunctionNames.EmittedFunctionNameCertificate
      (model := clightModel checked runtime)
      (clightContext := LP64ClightContext.context)
      directContext lowered.function where
  code := code
  lowered := lowered
  continuation := continuation
  placement := placement runtime continuation
  function_eq := rfl
  baseContext := resolved.context MkPair32.runtime
  declaration := internalDeclaration
  info := information
  sourceIdentifiersInjective := LP64ClightContext.sourceIdentifiersInjective
  requireFunction := requireFunction_eq
  active := by decide
  value_eq := value_eq
  emission := definition_eq

/-! ## The closed theorem -/

/--
`mkPair32`'s body is certified by `DataLineReady … true`: a constructor with two
object fields, no `size_t` field and four scalar bytes, followed by one
`sset` on it whose store offset
`8 + 8 * 2 + 0 = 24` fits in 32 bits and is a multiple of the alignment `4` of
`uint32_t`, then a `return`.
-/
theorem dataLineReady : DataLineReady directContext true code :=
  .constructor rfl (by decide) (by decide) (by decide)
    (.scalarSet (by decide) (by decide) .nil) (.return (uniqFVarId 4))

/--
The exact body certificate of `mkPair32`'s generated function at its entry
locals and memory, for the result relation `ScalarResultRelation`, for every
source execution of its body from the entry state.
-/
theorem bodyCertificate
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes : DataRuntimeIncludes runtime checked projectionIds)
    {primitives : LeanCodegen.Runtime.Primitives}
    (laws : DataPrimitiveLaws primitives)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {a b : Nat} {z : UInt32}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    {initialMemory entryMemory : Memory.State}
    {entryLocals :
      ClightSemantics.LocalEnvironment (clightModel checked runtime)}
    {entryTemps :
      ClightSemantics.TempEnvironment (clightModel checked runtime)}
    (entry :
      ClightSemantics.FunctionEntry1 (clightModel checked runtime)
        (allocator checked runtime) lowered.function (arguments a b z)
        initialMemory entryLocals entryTemps entryMemory)
    {sourceResult :
      ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState a b z) code sourceResult) :
    Nonempty
      (BodyCertificate
        (ScalarResultRelation checked runtime primitives projectionIds
          continuation.callContinuation entryLocals (BlockAllocation.entry entryMemory.nextBlock))
        directContext LP64ClightContext.context
        (Clight1FunctionEntry checked runtime)
        lowered continuation entryLocals entryTemps entryMemory JoinEnv.empty
        (entryState a b z) code sourceResult
        (placement runtime continuation)) := by
  obtain ⟨root⟩ := locatedRoot projectionIds continuation aFits bFits entry
  exact
    root.scalarBody_of_dataLine (certified := programCertificate)
      (functionDeclaration := internalDeclaration)
      includes.dataLine ⟨checked_input, rfl, functionNames runtime continuation⟩
      (DataLineHeader.ofSetterBuild Setters.emittedProgram rfl header_eq) laws
      dataLineReady (EmbeddedConstructorScalarHeapRelation.empty _ _)
      (entryState_typed a b z) (BlockAllocation.Extends.refl _) sourceExecution

/--
**The generated C function of `mkPair32` refines its impure LCNF body.**

`lowered.function` is the Clight function that the complete program
`checked`, assembled from the C file Lean emits for `mkPair32`, defines at
`identifier` (`function_mem`). For every runtime interface `runtime` that
includes the constructor, scalar-boxing, `lean_is_scalar`, scalar-setter and
reference-count layers (`DataRuntimeIncludes runtime checked projectionIds`),
every primitive set whose literal, box and unbox steps are concrete ones and
whose byte order is little-endian (`DataPrimitiveLaws`), all
`a b : Nat` below the small-`Nat` bound, every `z : UInt32`, memory and
continuation, and every source execution of the body
`let _x.4 := Pair32.mk x.1 y.2; sset _x.4[2, 0] := z.3; return _x.4` from the
entry state binding the parameters to `a`, `b` and `z`, the call of that
function on `lean_box(a)`, `lean_box(b)` and the 32-bit integer `z` in the
concrete Clight model `clightModel checked runtime` takes Clight steps to a
state related to the same source result by `ScalarResultRelation`: the
returned C value represents the returned source value, the final memory is
related to the final source state, and every constructor object of the final
source heap has its `size_t` and scalar area read back from its block.
-/
theorem execution
    {runtime : Concrete.Runtime.Interface}
    {projectionIds : ProjectionHeaderClight.Identifiers}
    (includes : DataRuntimeIncludes runtime checked projectionIds)
    {primitives : LeanCodegen.Runtime.Primitives}
    (laws : DataPrimitiveLaws primitives)
    {a b : Nat}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (z : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation (clightModel checked runtime))
    {sourceResult : ExecResult (LeanCodegen.Runtime.model primitives)}
    (sourceExecution :
      Exec (LeanCodegen.Runtime.model primitives) JoinEnv.empty
        (entryState a b z) code sourceResult) :
    ∃ entryLocals rootAllocation traces targetState,
      ClightSemantics.Steps (clightModel checked runtime)
          (Clight1FunctionEntry checked runtime)
          (.calling (.internal lowered.function) (arguments a b z)
            continuation initialMemory)
          traces targetState ∧
        ScalarResultRelation checked runtime primitives
          projectionIds continuation.callContinuation
          entryLocals rootAllocation sourceResult targetState :=
  BodyCertificate.exists_steps
    (Laws.functionEntry_nonempty checked runtime lowered.function
        (arguments a b z) initialMemory
        (by
          rw [lowered_parameters, lowered_variables]
          simp [sourceIdentifier_eq_iff, yName, zName, resultName])
        (by
          rw [lowered_parameters]
          intro parameter member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · exact .pointer _ _
          · exact .pointer _ _
          · exact .int _ _ _)
        (by rw [lowered_parameters]; rfl))
    (fun entry =>
      ⟨_, bodyCertificate includes laws continuation aFits bFits entry
          sourceExecution⟩)
    rfl

/-- The `Pair32.mk` object `lean_alloc_ctor` creates, before the `sset`. -/
def allocatedObject (a b : Nat) : LeanCodegen.Runtime.HeapObject :=
  LeanCodegen.Runtime.HeapObject.initialConstructor pairInfo
    [.tagged a, .tagged b]

/-- The little-endian bytes of `z`, as `lean_ctor_set_uint32` stores them. -/
def zBytes (z : UInt32) : List UInt8 :=
  [z.toUInt8, (z >>> 8).toUInt8, (z >>> 16).toUInt8, (z >>> 24).toUInt8]

/-- The source state after the constructor `let`. -/
def allocatedState (a b : Nat) (z : UInt32) : LeanCodegen.Runtime.State :=
  ((entryState a b z).allocateConstructor pairInfo
    [.tagged a, .tagged b]).1.write (uniqFVarId 4) (.heap 0)

/--
The source state after the body: `_x.4` points to the `Pair32.mk` object at
address `0`, whose scalar area holds the bytes of `z`.
-/
def finalState (a b : Nat) (z : UInt32) : LeanCodegen.Runtime.State :=
  (allocatedState a b z).replaceObject 0
    ((allocatedObject a b).withScalarBytes 0 (zBytes z))

theorem allocatedState_heap (a b : Nat) (z : UInt32) :
    (allocatedState a b z).heap 0 = some (allocatedObject a b) := by
  simp [allocatedState, allocatedObject, entryState,
    LeanCodegen.Runtime.State.write,
    LeanCodegen.Runtime.State.allocateConstructor,
    LeanCodegen.Runtime.State.allocate, LeanCodegen.Runtime.Heap.insert,
    LeanCodegen.Runtime.State.empty]

/-- The source heap after the body holds the `Pair32.mk` object at `0`. -/
theorem finalState_heap (a b : Nat) (z : UInt32) :
    (finalState a b z).heap 0 =
      some ((allocatedObject a b).withScalarBytes 0 (zBytes z)) := by
  simp [finalState, LeanCodegen.Runtime.State.replaceObject,
    LeanCodegen.Runtime.Heap.insert]

/-- `Pair32.mk` occupies `lean_align(8 + 8 * 2 + 4, 8) = 32` bytes. -/
theorem pair_blockBytes : constructorBlockBytes 2 0 4 = 32 :=
  rfl

/--
The header word of `Pair32.mk` is `0x00020020`: `m_tag = 0`, `m_other = 2`,
and `m_cs_sz = 32`.
-/
theorem pair_header :
    packedConstructorHeader 0 2 (constructorBlockBytes 2 0 4) = 0x00020020 := by
  rw [pair_blockBytes]
  decide

/-- `EndToEnd.literalPrimitives` satisfies the data-body primitive laws. -/
theorem literalPrimitives_dataLaws : DataPrimitiveLaws literalPrimitives where
  literal _ _ _ _ evaluation := evaluation
  boxing :=
    { box := fun _ _ _ _ _ evaluation => evaluation
      unbox := fun _ _ _ _ _ evaluation => evaluation }
  littleEndian := rfl

/--
The call of `mkPair32`'s generated C function on `lean_box(a)`, `lean_box(b)`
and `z`, for all `a b : Nat` below the small-`Nat` bound and every
`z : UInt32`, from every memory and continuation of the concrete Clight model
with the runtime `DataRuntime base checked projectionIds`, returns a pointer to
the start of a valid block whose `int` at byte 0 (`m_rc`) reads `1`, whose
32-bit word at byte 4 reads `0x00020020` (`pair_header`), whose packed header
tag (bits 24 to 31 of the 32-bit word at `Layout.packedHeaderOffset`) reads
`0`, the constructor index of `Pair32.mk`, whose object fields `0` and `1`
hold `lean_box(a)` and `lean_box(b)`, and whose unsigned byte at
`8 + 8 * 2 + i` (the scalar area after the two object fields, as
`ConstructorScalarRelation.scalarRead` reads it) is byte `i` of `zBytes z`,
the little-endian bytes of `z` that `lean_ctor_set_uint32` stored.
The returning state carries `continuation.callContinuation`, the given continuation without its
sequence, loop and switch frames.
-/
theorem returns
    (base : Concrete.Runtime.Interface)
    (projectionIds : ProjectionHeaderClight.Identifiers)
    {a b : Nat}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (z : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (DataRuntime base checked projectionIds))) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps
        (clightModel checked (DataRuntime base checked projectionIds))
        (Clight1FunctionEntry checked (DataRuntime base checked projectionIds))
        (.calling (.internal lowered.function) (arguments a b z) continuation
          initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation
          finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x00020020) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 0) ∧
      Memory.dereference (ProjectionHeaderClight.objectPointerType projectionIds)
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord a)) ∧
      Memory.dereference (ProjectionHeaderClight.objectPointerType projectionIds)
        finalMemory block (Layout.constructorObjectFieldOffset 1) .full
        (.long (taggedWord b)) ∧
      ∀ (index : Nat) (byte : UInt8),
        (zBytes z)[index]? = some byte →
          finalMemory.load .int8Unsigned block (Int.ofNat (8 + 8 * 2 + index)) =
            some (.int byte.toUInt32) := by
  have sourceExecution :
      Exec (LeanCodegen.Runtime.model literalPrimitives) JoinEnv.empty
        (entryState a b z) code (.returned (.heap 0) (finalState a b z)) := by
    refine .letStep
      (state' :=
        ((entryState a b z).allocateConstructor pairInfo
          [.tagged a, .tagged b]).1)
      (value := LeanCodegen.Runtime.Value.heap 0)
      (.constructor
        (values :=
          [LeanCodegen.Runtime.Value.tagged a,
            LeanCodegen.Runtime.Value.tagged b])
        (.cons (.fvar ?_) (.cons (.fvar ?_) .nil)) (by exact rfl)) ?_
    · simp [-uniqFVarId, LeanCodegen.Runtime.model, entryState_read_x]
    · simp [-uniqFVarId, LeanCodegen.Runtime.model, entryState_read_y]
    refine .scalarSet (object := LeanCodegen.Runtime.Value.heap 0)
      (value := LeanCodegen.Runtime.Value.scalar (.uint32 z))
      (state' := finalState a b z) ?_ ?_ ?_ ?_
    · simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
        LeanCodegen.Runtime.State.read, ctorLet, ctorDecl]
    · simp [LeanCodegen.Runtime.model, LeanCodegen.Runtime.State.write,
        LeanCodegen.Runtime.State.read, ctorLet, ctorDecl, entryState,
        LeanCodegen.Runtime.State.allocateConstructor,
        LeanCodegen.Runtime.State.allocate]
    · exact
        .constructor (allocatedState_heap a b z) rfl rfl rfl rfl
          (by simp [zBytes, pairInfo])
    · exact
        .return
          (by
            simp [LeanCodegen.Runtime.model, finalState, allocatedState,
              LeanCodegen.Runtime.State.write,
              LeanCodegen.Runtime.State.replaceObject,
              LeanCodegen.Runtime.State.read])
  obtain ⟨entryLocals, rootAllocation, traces, targetState, steps, related⟩ :=
    execution (DataRuntimeIncludes.dataRuntime base checked projectionIds)
      literalPrimitives_dataLaws aFits bFits z initialMemory continuation
      sourceExecution
  cases targetState with
  | returning value finalContinuation finalMemory =>
      obtain ⟨rfl, finalAllocation, _, stateRelated, valueRelated, scalars⟩ := related
      obtain ⟨_, rfl⟩ := EmbeddedValueRelation.heap_iff.mp valueRelated
      have constructor :=
        stateRelated.constructors 0 _ [.tagged a, .tagged b] [] _
          (finalState_heap a b z) rfl
      obtain ⟨xValue, xRelated, xRead⟩ :=
        constructor.layout.objectFieldRead 0 (.tagged a) rfl
      obtain ⟨yValue, yRelated, yRead⟩ :=
        constructor.layout.objectFieldRead 1 (.tagged b) rfl
      cases xRelated
      cases yRelated
      have scalarArea :=
        scalars 0 _ [.tagged a, .tagged b] [] (zBytes z) (finalState_heap a b z)
          rfl
      obtain ⟨rc, rcRead, encodes⟩ := constructor.headerRead.rcRead
      have singleThreaded :
          LeanCodegen.Runtime.RefCount.Encodes (.singleThreaded 1) rc :=
        encodes
      have rc_eq : rc = 1 :=
        Int32.toInt_inj.mp (by simpa using singleThreaded.2)
      subst rc_eq
      have one_eq : (1 : Int32).toUInt32 = 1 := by decide
      rw [one_eq] at rcRead
      exact
        ⟨traces, finalMemory, _, steps,
          constructor.layout.validBlock, rcRead,
          (by
            rw [← pair_header]
            exact constructor.headerRead.headerWordRead),
          constructor.layout.tagRead, xRead, yRead, scalarArea.scalarRead⟩
  | _ => cases related

/--
`returns` for the fixed runtime `dispatcher checked`, the data runtime
layers over the empty interface (`EndToEnd.dispatcher`): the same statement
in the concrete Clight model `clightModel checked (dispatcher checked)`.
-/
theorem returns_dispatcher
    {a b : Nat}
    (aFits : a < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (bFits : b < LeanCodegen.Runtime.smallNatBound RuntimeLimits.lean64)
    (z : UInt32)
    (initialMemory : Memory.State)
    (continuation :
      ClightSemantics.Continuation
        (clightModel checked (dispatcher checked))) :
    ∃ traces finalMemory block,
      ClightSemantics.Steps
        (clightModel checked (dispatcher checked))
        (Clight1FunctionEntry checked (dispatcher checked))
        (.calling (.internal lowered.function) (arguments a b z) continuation
          initialMemory)
        traces
        (.returning (.pointer block Offset.zero) continuation.callContinuation
          finalMemory) ∧
      finalMemory.validBlock block ∧
      finalMemory.load .int32 block 0 = some (.int 1) ∧
      finalMemory.load .int32 block 4 = some (.int 0x00020020) ∧
      Memory.dereference ProjectionHeaderClight.signedIntType finalMemory
        block Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8)
        (.int 0) ∧
      Memory.dereference (ProjectionHeaderClight.objectPointerType dispatcherIds)
        finalMemory block (Layout.constructorObjectFieldOffset 0) .full
        (.long (taggedWord a)) ∧
      Memory.dereference (ProjectionHeaderClight.objectPointerType dispatcherIds)
        finalMemory block (Layout.constructorObjectFieldOffset 1) .full
        (.long (taggedWord b)) ∧
      ∀ (index : Nat) (byte : UInt8),
        (zBytes z)[index]? = some byte →
          finalMemory.load .int8Unsigned block (Int.ofNat (8 + 8 * 2 + index)) =
            some (.int byte.toUInt32) :=
  returns dispatcherBase dispatcherIds aFits bFits z initialMemory
    continuation

end LeanCodegen.EndToEnd.MkPair32
