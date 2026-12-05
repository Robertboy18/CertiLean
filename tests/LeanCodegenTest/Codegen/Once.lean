/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Simulation.Concrete.Body.Ground
import LeanCodegen.Simulation.Concrete.Body.OnceRead
import LeanCodegen.Runtime.Header.Clight1
import LeanCodegen.Runtime.Header.Once
import LeanCodegen.Tactic.Axioms

/-!
# A warm once-cell

`onceInput` is the Clight program of the two globals Lean 4.35's compiler emits for an extracted
closed term `c` (`EmitC.Direct`, the `.closedTerm` items): the once-cell `l_c_once` with the
initializer `LEAN_ONCE_CELL_INITIALIZER` (`OnceCellClight.initializerData`) and the value slot
`l_c` (`lean_object *`, no initializer). `onceInput_warm` is an instance of
`OnceStatics.Warm`: in the memory that the two stores of `lean_obj_once_cold` make from the
initial memory of `onceInput` (the word of `lean_box(42)` into the slot, then 1 into the state of
the cell), the one-entry table of `c` with the stored value `.tagged 42` is warm, by
`OnceStatics.warm_singleton_of_stores`. `onceInput_cold` checks that the initial memory itself
holds the state 0 in the cell, so that a read there takes the cold path of `lean_obj_once`.

`warmOnceBody` gives the resources `OnceExecution.WarmBodyExecution` of the warm path of
`lean_obj_once(loc, tok, init)` in the concrete model of a checked program, from a cell whose
`state` (at offset 0) loads the 32-bit integer 1 and a slot whose 64-bit word loads the returned
value. `onceProgram_warm_call` applies `OnceExecution.WarmBodyExecution.steps` (through
`warmOnceBody`) in the concrete model of `onceProgram` (`onceInput` with its checked
composites): in the same warmed memory, the call `lean_obj_once(&l_c, &l_c_once, init)` of the
Clight body `OnceHeaderClight.onceFunction` returns the word of `lean_box(42)` to every caller,
for every runtime interface, and leaves the memory unchanged.

`onceDefinitions_cellItem`: a unit with the once cell `l_c_once` gets the Clight1 form of this
body of `lean_obj_once` (`OnceHeaderClight.clight1Function`, its parameters in memory), at the
identifiers `onceIds` that the LP64 context resolves (`onceIds_eq`), among its header definitions
(`ToClight.onceDefinitions`). `clight1Function_eq_restore`: that form is the `clightgen` body with
its parameters restored to memory (`Clight1.RestoreLiftedBindings.function`).
`onceDefinitions_scalarItems`: a unit with the cell `l_d_once` and the `uint8_t` slot `l_d` of a
closed term of the IR type `uint8` (`scalarOnceKinds_scalarItems`) also gets the Clight1 function
of `lean_uint8_once` (`OnceHeaderClight.clight1TypedFunction` at `uint8_t`), at the identifiers of
`onceIds` with the functions `lean_uint8_once` and `lean_uint8_once_cold`.
-/

open Lean
open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.CompCert.V318.Concrete.Runtime
open LeanCodegen.EmitC

namespace LeanCodegenTest.Codegen.Once

/-- The identifier of the value slot `l_c`. -/
abbrev slotIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c"

/-- The identifier of the once-cell `l_c_once`. -/
abbrev cellIdent : Clight.Ident := LP64ClightContext.sourceIdentifier "l_c_once"

/-- The program of the once-cell and the value slot of one extracted closed term. -/
def onceInput : Clight.ProgramInput where
  compositeTypes := [OnceCellClight.composite LP64ClightContext.onceCellIdentifiers]
  definitions := [
    (cellIdent, .variable
      { info := OnceCellClight.type LP64ClightContext.onceCellIdentifiers
        initializers := OnceCellClight.initializerData
        readonly := false
        volatile := false }),
    (slotIdent, .variable
      { info := RuntimeHeaderClight.objectPointerType LP64ClightContext.context
        initializers := [.space 8]
        readonly := false
        volatile := false })]
  publicNames := []
  main := slotIdent

/-- The once-cell is the first block. -/
theorem cell_symbol : (Global.ofProgram onceInput).findSymbol cellIdent = some .one := by
  decide +kernel

/-- The value slot is the second block. -/
theorem slot_symbol :
    (Global.ofProgram onceInput).findSymbol slotIdent = some (.bit0 .one) := by
  decide +kernel

/-- The initial memory of `onceInput` exists. -/
theorem initialMemory_isSome : (Global.initialMemory onceInput).isSome = true := by
  decide +kernel

/-- The state of the once-cell is 0 in the initial memory: a read there runs the cold path. -/
theorem onceInput_cold :
    ((Global.initialMemory onceInput).bind fun memory => memory.load .int32 .one 0) =
      some (.int 0) := by
  decide +kernel

/-- The two stores of `lean_obj_once_cold` succeed in the initial memory of `onceInput`: the word
of `lean_box(42)` into the slot, then 1 into the state of the cell. -/
theorem stores_isSome :
    ((Global.initialMemory onceInput).bind fun memory =>
      (memory.store .int64 (.bit0 .one) 0 (.long (taggedWord 42))).bind fun stored =>
        stored.store .int32 .one 0 (.int 1)).isSome = true := by
  decide +kernel

/--
THE BAR instance of `OnceStatics.Warm`: in the memory obtained from the initial memory of
`onceInput` by the two stores of `lean_obj_once_cold` for the value `lean_box(42)`, the one-entry
table of `c` with the stored value `.tagged 42` is warm, with the slot and the cell as the
reserved set, in the world `BlockAllocation.identity` of that memory.
-/
theorem onceInput_warm :
    ∃ initial stored warmed,
      Global.initialMemory onceInput = some initial ∧
      initial.store .int64 (.bit0 .one) 0 (.long (taggedWord 42)) = some stored ∧
      stored.store .int32 .one 0 (.int 1) = some warmed ∧
      (OnceStatics.mk [(`c, slotIdent, cellIdent)] fun _ => .tagged 42).Warm onceInput
        (fun block => block = .bit0 .one ∨ block = .one) (BlockAllocation.identity warmed)
        warmed := by
  obtain ⟨initial, initialized⟩ := Option.isSome_iff_exists.mp initialMemory_isSome
  have both := stores_isSome
  rw [initialized, Option.bind_some] at both
  cases storeSlot : initial.store .int64 (.bit0 .one) 0 (.long (taggedWord 42)) with
  | none =>
      rw [storeSlot, Option.bind_none] at both
      cases both
  | some stored =>
      rw [storeSlot, Option.bind_some] at both
      obtain ⟨warmed, storeCell⟩ := Option.isSome_iff_exists.mp both
      exact ⟨initial, stored, warmed, initialized, storeSlot, storeCell,
        OnceStatics.warm_singleton_of_stores slot_symbol cell_symbol (.inl rfl) (.inr rfl)
          (by decide) ⟨.tagged 42 (by decide), trivial⟩ trivial storeSlot storeCell⟩

/-- `onceInput` with its checked composite environment. -/
def onceProgram : CheckedProgram where
  input := onceInput
  composites :=
    (buildCompositeEnvironment onceInput.compositeTypes).toOption.getD CompositeEnvironment.empty
  compositeCheck := by kernel_rfl

/-- Identifiers of `lean_obj_once` over the LP64 once-cell members. -/
def onceIds : OnceHeaderClight.Identifiers where
  objectComposite := LP64ClightContext.sourceIdentifier "lean_object"
  cell := LP64ClightContext.onceCellIdentifiers
  slotParameter := LP64ClightContext.sourceIdentifier "loc"
  cellParameter := LP64ClightContext.sourceIdentifier "tok"
  initParameter := LP64ClightContext.sourceIdentifier "init"
  once := LP64ClightContext.sourceIdentifier "lean_obj_once"
  onceCold := LP64ClightContext.sourceIdentifier "lean_obj_once_cold"
  callTemporary := LP64ClightContext.sourceIdentifier "_t'1"

/-- The LP64 context resolves the identifiers of `lean_obj_once` (`OnceHeaderClight.identifiers`)
to `onceIds`. -/
theorem onceIds_eq : OnceHeaderClight.identifiers LP64ClightContext.context = .ok onceIds := rfl

/-- The item `static lean_once_cell_t l_c_once = LEAN_ONCE_CELL_INITIALIZER;` that EmitC emits for
the closed term `l_c`. -/
def cellItem : Surface.ExternalItem :=
  .globalDefinition {
    linkage := .internal
    const := false
    type := .named OnceCellClight.typeName
    name := "l_c_once"
    initializer := some (.expression
      (.global OnceCellClight.initializerName (.named OnceCellClight.typeName))) }

/-- The header definitions of a unit with the once cell `l_c_once` (`ToClight.onceDefinitions`)
define `lean_obj_once` as `OnceHeaderClight.clight1Function onceIds`. -/
theorem onceDefinitions_cellItem :
    ToClight.onceDefinitions LP64ClightContext.context [cellItem] =
      .ok [(onceIds.once, .function (.internal (OnceHeaderClight.clight1Function onceIds)))] :=
  rfl

/-- The items `static lean_once_cell_t l_d_once = LEAN_ONCE_CELL_INITIALIZER;` and
`static uint8_t l_d;` that EmitC emits for a closed term `l_d` of the IR type `uint8`. -/
def scalarItems : List Surface.ExternalItem :=
  [.globalDefinition {
      linkage := .internal
      const := false
      type := .named OnceCellClight.typeName
      name := "l_d_once"
      initializer := some (.expression
        (.global OnceCellClight.initializerName (.named OnceCellClight.typeName))) },
    .globalDefinition {
      linkage := .internal
      const := false
      type := .uint8
      name := "l_d"
      initializer := none }]

/-- The unit `scalarItems` reads its closed term through `lean_uint8_once`. -/
theorem scalarOnceKinds_scalarItems : ToClight.scalarOnceKinds scalarItems = [.uint8] :=
  rfl

/-- The header definitions of the unit `scalarItems` (`ToClight.onceDefinitions`) define
`lean_obj_once` as `OnceHeaderClight.clight1Function onceIds` and `lean_uint8_once` as the Clight1
once function at `uint8_t` of the identifiers `onceIds` with the functions `lean_uint8_once` and
`lean_uint8_once_cold`. -/
theorem onceDefinitions_scalarItems :
    ToClight.onceDefinitions LP64ClightContext.context scalarItems =
      .ok [(onceIds.once, .function (.internal (OnceHeaderClight.clight1Function onceIds))),
        (LP64ClightContext.sourceIdentifier "lean_uint8_once",
          .function (.internal (OnceHeaderClight.clight1TypedFunction
            { onceIds with
              once := LP64ClightContext.sourceIdentifier "lean_uint8_once"
              onceCold := LP64ClightContext.sourceIdentifier "lean_uint8_once_cold" }
            ScalarClight.uint8Type)))] := by
  have slotType :
      ToClight.ofType LP64ClightContext.context .uint8 = .ok ScalarClight.uint8Type := by
    simp [ToClight.ofType, ScalarClight.uint8Type, Pure.pure, Except.pure]
  unfold ToClight.onceDefinitions
  rw [scalarOnceKinds_scalarItems]
  simp only [List.mapM_cons, List.mapM_nil, ToClight.scalarOnceDefinition,
    OnceHeaderClight.ScalarOnceKind.surfaceType, slotType]
  rfl

/-- The items that EmitC emits for a closed term `l_e` of the IR type `float32` and a closed term
`l_f` of the IR type `float`: the once cells `l_e_once` and `l_f_once`, and the slots
`static float l_e;` and `static double l_f;`. -/
def floatItems : List Surface.ExternalItem :=
  [.globalDefinition {
      linkage := .internal
      const := false
      type := .named OnceCellClight.typeName
      name := "l_e_once"
      initializer := some (.expression
        (.global OnceCellClight.initializerName (.named OnceCellClight.typeName))) },
    .globalDefinition {
      linkage := .internal
      const := false
      type := .float32
      name := "l_e"
      initializer := none },
    .globalDefinition {
      linkage := .internal
      const := false
      type := .named OnceCellClight.typeName
      name := "l_f_once"
      initializer := some (.expression
        (.global OnceCellClight.initializerName (.named OnceCellClight.typeName))) },
    .globalDefinition {
      linkage := .internal
      const := false
      type := .float64
      name := "l_f"
      initializer := none }]

/-- The unit `floatItems` reads its closed terms through `lean_float32_once` and
`lean_float_once`. -/
theorem scalarOnceKinds_floatItems : ToClight.scalarOnceKinds floatItems = [.float32, .float] :=
  rfl

/-- The header definitions of the unit `floatItems` (`ToClight.onceDefinitions`) define
`lean_obj_once` as `OnceHeaderClight.clight1Function onceIds`, `lean_float32_once` as the Clight1
once function at `float` and `lean_float_once` as the Clight1 once function at `double`, of the
identifiers `onceIds` with the functions of each read and its cold path. -/
theorem onceDefinitions_floatItems :
    ToClight.onceDefinitions LP64ClightContext.context floatItems =
      .ok [(onceIds.once, .function (.internal (OnceHeaderClight.clight1Function onceIds))),
        (LP64ClightContext.sourceIdentifier "lean_float32_once",
          .function (.internal (OnceHeaderClight.clight1TypedFunction
            { onceIds with
              once := LP64ClightContext.sourceIdentifier "lean_float32_once"
              onceCold := LP64ClightContext.sourceIdentifier "lean_float32_once_cold" }
            ScalarClight.float32Type))),
        (LP64ClightContext.sourceIdentifier "lean_float_once",
          .function (.internal (OnceHeaderClight.clight1TypedFunction
            { onceIds with
              once := LP64ClightContext.sourceIdentifier "lean_float_once"
              onceCold := LP64ClightContext.sourceIdentifier "lean_float_once_cold" }
            ScalarClight.float64Type)))] := by
  have floatType :
      ToClight.ofType LP64ClightContext.context .float32 = .ok ScalarClight.float32Type := by
    simp [ToClight.ofType, ScalarClight.float32Type, Pure.pure, Except.pure]
  have doubleType :
      ToClight.ofType LP64ClightContext.context .float64 = .ok ScalarClight.float64Type := by
    simp [ToClight.ofType, ScalarClight.float64Type, Pure.pure, Except.pure]
  unfold ToClight.onceDefinitions
  rw [scalarOnceKinds_floatItems]
  simp only [List.mapM_cons, List.mapM_nil, ToClight.scalarOnceDefinition,
    OnceHeaderClight.ScalarOnceKind.surfaceType, floatType, doubleType]
  rfl

/-- The cold path of `lean_float_once` that the program declares among its external functions
(`RuntimeHeaderClight.scalarOnceColdSpec`):
`double lean_float_once_cold(double *loc, lean_once_cell_t *tok, double (*init)(void))`
(`lean.h:3577`). -/
example :
    RuntimeHeaderClight.scalarOnceColdSpec LP64ClightContext.context .float =
      { name := "lean_float_once_cold"
        arguments := [.pointer ScalarClight.float64Type Clight.noAttr,
          .pointer (RuntimeHeaderClight.onceCellType LP64ClightContext.context) Clight.noAttr,
          .pointer (.function [] ScalarClight.float64Type Clight.defaultCallingConvention)
            Clight.noAttr]
        result := ScalarClight.float64Type } :=
  rfl

/-- `OnceHeaderClight.clight1Function` is the `clightgen` function `OnceHeaderClight.onceFunction`
with its parameters restored to memory (`Clight1.RestoreLiftedBindings.function`, no lifted source
local), for pairwise distinct parameter and temporary identifiers. -/
theorem clight1Function_eq_restore (ids : OnceHeaderClight.Identifiers)
    (separated :
      [ids.slotParameter, ids.cellParameter, ids.initParameter, ids.callTemporary].Nodup) :
    OnceHeaderClight.clight1Function ids =
      Clight1.RestoreLiftedBindings.function [] (OnceHeaderClight.onceFunction ids) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at separated
  obtain ⟨⟨slotCell, slotInit, slotTemporary⟩, ⟨cellInit, cellTemporary⟩, initTemporary⟩ :=
    separated
  simp [OnceHeaderClight.clight1Function, OnceHeaderClight.onceFunction,
    Clight1.RestoreLiftedBindings.function, Clight1.RestoreLiftedBindings.statement,
    Clight1.RestoreLiftedBindings.expression, Clight1.RestoreLiftedBindings.bindingType?,
    Clight1.RestoreLiftedBindings.remainingTemporaries,
    Clight1.RestoreLiftedBindings.containsIdentifier,
    OnceHeaderClight.clight1WarmCondition, OnceHeaderClight.warmCondition,
    OnceHeaderClight.clight1StateRead, OnceHeaderClight.stateRead,
    OnceHeaderClight.clight1CellArgument, OnceHeaderClight.cellArgument,
    OnceHeaderClight.clight1SlotRead, OnceHeaderClight.slotRead,
    OnceHeaderClight.clight1SlotArgument, OnceHeaderClight.slotArgument,
    OnceHeaderClight.clight1ColdCall, OnceHeaderClight.coldCall,
    OnceHeaderClight.clight1InitArgument, OnceHeaderClight.initArgument,
    ScalarClight.one, slotCell, slotInit, slotTemporary, cellInit, cellTemporary, initTemporary]

/-- The memory after the two stores of `lean_obj_once_cold` for `lean_box(42)`. -/
def warmedMemory : Option Memory.State :=
  (Global.initialMemory onceInput).bind fun memory =>
    (memory.store .int64 (.bit0 .one) 0 (.long (taggedWord 42))).bind fun stored =>
      stored.store .int32 .one 0 (.int 1)

theorem warmedMemory_isSome : warmedMemory.isSome = true := by
  decide +kernel

theorem warmedMemory_state :
    warmedMemory.bind (fun memory => memory.load .int32 .one (Int.ofNat (0 : Offset).toNat)) =
      some (.int 1) := by
  decide +kernel

theorem warmedMemory_slot :
    warmedMemory.bind
        (fun memory => memory.load .int64 (.bit0 .one) (Int.ofNat (0 : Offset).toNat)) =
      some (.long (taggedWord 42)) := by
  decide +kernel

theorem onceIds_separated :
    [onceIds.slotParameter, onceIds.cellParameter, onceIds.initParameter,
      onceIds.callTemporary].Nodup := by
  decide +kernel

theorem onceProgram_stateOffset :
    FieldLayout.structFieldOffset onceProgram.composites onceIds.cell.composite
        onceIds.cell.state =
      some (Offset.zero, .full) := by
  decide +kernel

/-- The warm path of `lean_obj_once(loc, tok, init)` in the concrete model of a checked program,
for pairwise distinct parameter and temporary identifiers, a cell layout with `state` at offset
zero, a cell whose `state` loads the 32-bit integer 1, and a slot whose 64-bit word loads a value
`target` that the `lean_object *` to `lean_object *` cast keeps. The call returns `target`. -/
def warmOnceBody {program : CheckedProgram} {runtime : Runtime.Interface}
    {ids : OnceHeaderClight.Identifiers} {memory : Memory.State}
    {slotBlock cellBlock : Block} {slotOffset cellOffset : Offset} {initValue target : Value}
    (separated :
      [ids.slotParameter, ids.cellParameter, ids.initParameter, ids.callTemporary].Nodup)
    (stateOffset :
      FieldLayout.structFieldOffset program.composites ids.cell.composite ids.cell.state =
        some (Offset.zero, .full))
    (cellState : memory.load .int32 cellBlock (Int.ofNat cellOffset.toNat) = some (.int 1))
    (slotContent : memory.load .int64 slotBlock (Int.ofNat slotOffset.toNat) = some target)
    (cast :
      Scalar.cast (Memory.scalarContext program.composites) target
          (OnceHeaderClight.objectPointerType ids) (OnceHeaderClight.objectPointerType ids)
          memory =
        some target) :
    OnceExecution.WarmBodyExecution (clightModel program runtime)
      (Clight2FunctionEntry program runtime) ids (.pointer slotBlock slotOffset)
      (.pointer cellBlock cellOffset) initValue (.int 1) (Scalar.valueOfBool true) target target
      memory where
  locals := ClightSemantics.emptyLocalEnvironment _
  temps :=
    (((ClightSemantics.createUndefinedTemps _ (OnceHeaderClight.onceFunction ids).temporaries).set
      ids.slotParameter (Value.pointer slotBlock slotOffset)).set ids.cellParameter
        (Value.pointer cellBlock cellOffset)).set ids.initParameter initValue
  entry := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at separated
    obtain ⟨⟨slotCell, slotInit, slotTemporary⟩, ⟨cellInit, cellTemporary⟩, initTemporary⟩ :=
      separated
    refine .intro ?_ ?_ ?_ (.nil _ _) ?_
    · simp [OnceHeaderClight.onceFunction]
    · simp [OnceHeaderClight.onceFunction, slotCell, slotInit, cellInit]
    · simp [OnceHeaderClight.onceFunction, slotTemporary, cellTemporary, initTemporary]
    · rfl
  slotParameter := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at separated
    obtain ⟨⟨slotCell, slotInit, slotTemporary⟩, ⟨cellInit, cellTemporary⟩, initTemporary⟩ :=
      separated
    simp [ClightSemantics.TempEnvironment.set, slotCell, slotInit]
  cellParameter := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at separated
    obtain ⟨⟨slotCell, slotInit, slotTemporary⟩, ⟨cellInit, cellTemporary⟩, initTemporary⟩ :=
      separated
    simp [ClightSemantics.TempEnvironment.set, cellInit]
  slotBlock := slotBlock
  slotOffset := slotOffset
  slotValue_eq := rfl
  slotLoad := by
    show memory.loadPointer .int64 slotBlock slotOffset = _
    rw [Memory.State.loadPointer_eq]
    exact slotContent
  cellBlock := cellBlock
  cellOffset := cellOffset
  cellValue_eq := rfl
  cellByReference := rfl
  stateDelta := Offset.zero
  stateBitfield := .full
  stateOffset := stateOffset
  stateLoad := by
    show memory.loadPointer .int32 cellBlock (Offset.add cellOffset Offset.zero) = _
    rw [Memory.State.loadPointer_eq, Offset.add_zero]
    exact cellState
  comparison := rfl
  warm := rfl
  returnCast := cast
  freeLocals := rfl

/--
THE BAR instance of `OnceExecution.WarmBodyExecution` (by `warmOnceBody`): in the memory after the
two stores of `lean_obj_once_cold` for `lean_box(42)`, a call of `lean_obj_once(&l_c, &l_c_once,
init)` returns the word of `lean_box(42)` to every caller, with the memory unchanged, in the
concrete model of `onceProgram` for every runtime interface.
-/
theorem onceProgram_warm_call :
    ∃ warmed, warmedMemory = some warmed ∧
      ∀ (runtime : Runtime.Interface) (initValue : Value) (caller : Clight.Function)
        (result : Clight.Ident)
        (callerLocals : ClightSemantics.LocalEnvironment (clightModel onceProgram runtime))
        (callerTemps : ClightSemantics.TempEnvironment (clightModel onceProgram runtime))
        (continuation : ClightSemantics.Continuation (clightModel onceProgram runtime)),
        ClightSemantics.Steps (clightModel onceProgram runtime)
          (Clight2FunctionEntry onceProgram runtime)
          (.calling (.internal (OnceHeaderClight.onceFunction onceIds))
            [.pointer (.bit0 .one) 0, .pointer .one 0, initValue]
            (.call (some result) caller callerLocals callerTemps continuation) warmed)
          [runtime.emptyTrace, runtime.emptyTrace, runtime.emptyTrace, runtime.emptyTrace,
            runtime.emptyTrace]
          (.executing caller .skip continuation callerLocals
            (callerTemps.set result (.long (taggedWord 42))) warmed) := by
  obtain ⟨warmed, warmedEq⟩ := Option.isSome_iff_exists.mp warmedMemory_isSome
  have state := warmedMemory_state
  have slot := warmedMemory_slot
  rw [warmedEq, Option.bind_some] at state slot
  refine ⟨warmed, warmedEq, fun runtime initValue caller result callerLocals callerTemps
    continuation => ?_⟩
  exact (warmOnceBody (runtime := runtime) (initValue := initValue) onceIds_separated
    onceProgram_stateOffset state slot rfl).steps caller result callerLocals callerTemps
    continuation

/-- `lean_obj_once` at the LP64 identifiers has the type of `lean_obj_once_cold`. -/
example (ids : OnceHeaderClight.Identifiers) :
    ClightSemantics.functionType (OnceHeaderClight.onceFunction ids) =
      OnceHeaderClight.coldFunctionType ids :=
  OnceHeaderClight.onceFunction_type ids

/-- info: #assert_axioms: checked 17, all within [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#assert_axioms cell_symbol slot_symbol initialMemory_isSome onceInput_cold stores_isSome
  onceInput_warm warmedMemory_isSome warmedMemory_state warmedMemory_slot onceIds_separated
  onceProgram_stateOffset onceProgram_warm_call onceIds_eq onceDefinitions_cellItem
  scalarOnceKinds_scalarItems onceDefinitions_scalarItems clight1Function_eq_restore

end LeanCodegenTest.Codegen.Once
