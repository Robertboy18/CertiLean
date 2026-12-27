/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.Call
public import CertiLean.Runtime.Header.Once

/-!
# The warm path of the Clight1 once read

`OnceHeaderClight.clight1Function` is the function of `lean_obj_once` (`lean.h` lines 3821-3826)
that a lowered unit defines: its parameters `loc`, `tok` and `init` live in memory blocks that the
function entry allocates. The scalar once reads of `lean.h` (`lean_uint8_once` to
`lean_float_once`, lines 3828-3889) have the same body at the type `T` of their slot:
`OnceHeaderClight.clight1TypedFunction ids valueType` is that function for the slot type
`valueType`, and `clight1Function ids` is it, by definition, at `objectPointerType ids`
(`lean_object *`).

`OnceExecution.Clight1CellStateExecution` collects the target-model resources of the test
`tok->state == 1` that its warm and cold paths share, and its `conditionEvaluation` evaluates
it. `OnceExecution.Clight1TypedWarmExecution` extends it with the resources of the warm path,
and `OnceExecution.Clight1TypedWarmExecution.steps` runs one call: when `tok->state` reads a value
equal to `1`, the call returns the value loaded from `*loc`, cast to `valueType`, in the memory
after the release of the parameter blocks, and the cold path is not called. At
`objectPointerType ids` this is the warm call of `lean_obj_once`.
-/

@[expose] public section

namespace CertiLean.EmitC.OnceHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- `T (void)`, the type of the initializer of a slot of type `valueType`. -/
def typedInitFunctionType (valueType : Clight.CType) : Clight.CType :=
  .function [] valueType Clight.defaultCallingConvention

/-- `T (*)(void)`, the type of `init` of the once read whose slot has the type `valueType`. -/
def typedInitPointerType (valueType : Clight.CType) : Clight.CType :=
  .pointer (typedInitFunctionType valueType) Clight.noAttr

/-- The parameter types of the once read whose slot has the type `valueType`, and of its cold
path. -/
def typedParameterTypes (ids : Identifiers) (valueType : Clight.CType) : List Clight.CType :=
  [ToClight.pointerType valueType, cellPointerType ids, typedInitPointerType valueType]

/-- The Clight type of the once read whose slot has the type `valueType`, and of its cold path. -/
def typedOnceFunctionType (ids : Identifiers) (valueType : Clight.CType) : Clight.CType :=
  .function (typedParameterTypes ids valueType) valueType Clight.defaultCallingConvention

/-- The Clight1 read of the parameter `loc` of type `valueType *`, from its memory block. -/
def clight1TypedSlotArgument (ids : Identifiers) (valueType : Clight.CType) : Clight.Expr :=
  .variable ids.slotParameter (ToClight.pointerType valueType)

/-- The Clight1 read of the parameter `init` of type `valueType (*)(void)`, from its memory
block. -/
def clight1TypedInitArgument (ids : Identifiers) (valueType : Clight.CType) : Clight.Expr :=
  .variable ids.initParameter (typedInitPointerType valueType)

/-- The Clight1 `*loc` at the slot type `valueType`. -/
def clight1TypedSlotRead (ids : Identifiers) (valueType : Clight.CType) : Clight.Expr :=
  .dereference (clight1TypedSlotArgument ids valueType) valueType

/-- The Clight1 `_t'1 = cold(loc, tok, init);` of the once read whose slot has the type
`valueType`, for the cold path `ids.onceCold`. -/
def clight1TypedColdCall (ids : Identifiers) (valueType : Clight.CType) : Clight.Statement :=
  .call (some ids.callTemporary) (.variable ids.onceCold (typedOnceFunctionType ids valueType))
    [clight1TypedSlotArgument ids valueType, clight1CellArgument ids,
      clight1TypedInitArgument ids valueType]

/-- The Clight1 function of the once read whose slot has the type `valueType`: the function
`clight1Function` of `lean_obj_once` with `valueType` for `lean_object *`,
`if (tok->state == 1) return *loc; _t'1 = cold(loc, tok, init); return _t'1;`. -/
def clight1TypedFunction (ids : Identifiers) (valueType : Clight.CType) : Clight.Function where
  returnType := valueType
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.slotParameter, ToClight.pointerType valueType),
    (ids.cellParameter, cellPointerType ids), (ids.initParameter, typedInitPointerType valueType)]
  variables := []
  temporaries := [(ids.callTemporary, valueType)]
  body :=
    .sequence
      (.ifThenElse (clight1WarmCondition ids) (.return (some (clight1TypedSlotRead ids valueType)))
        .skip)
      (.sequence (clight1TypedColdCall ids valueType)
        (.return (some (.tempVariable ids.callTemporary valueType))))

end CertiLean.EmitC.OnceHeaderClight

namespace CertiLean.EmitC.OnceExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.Clight1.InternalExecution
open OnceHeaderClight

/-- Target-model resources of the Clight1 test `tok->state == 1` of the once read, shared by its
warm and cold paths: the local and temporary environments of the body, the read of the parameter
`tok` from its block as a pointer to the once cell, the load of the cell's `state` field and its
comparison with `1`, of result `comparisonValue`. -/
structure Clight1CellStateExecution
    (model : ClightSemantics.Model)
    (ids : Identifiers)
    (cellValue stateValue comparisonValue : model.Value)
    (bodyMemory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  cellParameter :
    LocalRead model locals bodyMemory ids.cellParameter (cellPointerType ids) cellValue
  cellBlock : model.Block
  cellOffset : model.Offset
  cellValue_eq : cellValue = model.pointerValue cellBlock cellOffset
  cellByReference :
    model.dereference (OnceCellClight.type ids.cell) bodyMemory cellBlock cellOffset
      model.fullBitfield (model.pointerValue cellBlock cellOffset)
  stateDelta : model.Offset
  stateBitfield : model.Bitfield
  stateOffset :
    model.structFieldOffset ids.cell.composite ids.cell.state = some (stateDelta, stateBitfield)
  stateLoad :
    model.dereference signedIntType bodyMemory cellBlock (model.addOffset cellOffset stateDelta)
      stateBitfield stateValue
  comparison :
    model.binary .equal stateValue signedIntType (model.intValue (UInt32.ofNat 1))
        signedIntType bodyMemory =
      some comparisonValue

section Clight1CellState

variable
    {model : ClightSemantics.Model}
    {ids : Identifiers}
    {cellValue stateValue comparisonValue : model.Value}
    {bodyMemory : model.Memory}
    (execution :
      Clight1CellStateExecution model ids cellValue stateValue comparisonValue bodyMemory)

include execution in
/-- The Clight1 `tok->state` evaluates to the loaded state. -/
theorem Clight1CellStateExecution.stateEvaluation :
    ClightSemantics.EvalExpr model execution.locals execution.temps bodyMemory
      (clight1StateRead ids) stateValue := by
  have cellEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps bodyMemory
        (clight1CellArgument ids)
        (model.pointerValue execution.cellBlock execution.cellOffset) := by
    rw [← execution.cellValue_eq]
    exact execution.cellParameter.evaluation
  have cellDereference :
      ClightSemantics.EvalExpr model execution.locals execution.temps bodyMemory
        (.dereference (clight1CellArgument ids) (OnceCellClight.type ids.cell))
        (model.pointerValue execution.cellBlock execution.cellOffset) :=
    .lvalue (.dereference cellEvaluation) execution.cellByReference
  exact .lvalue (.structField cellDereference rfl execution.stateOffset) execution.stateLoad

include execution in
/-- The Clight1 `tok->state == 1` evaluates to the comparison value. -/
theorem Clight1CellStateExecution.conditionEvaluation :
    ClightSemantics.EvalExpr model execution.locals execution.temps bodyMemory
      (clight1WarmCondition ids) comparisonValue :=
  .binary execution.stateEvaluation .constInt execution.comparison

end Clight1CellState

/-- Target-model resources for the warm path of the Clight1 once read whose slot has the type
`valueType` (`OnceHeaderClight.clight1TypedFunction`; at `objectPointerType ids` the body
`clight1Function` of `lean_obj_once`): the test `tok->state == 1` (`Clight1CellStateExecution`),
the function entry, the parameter `loc`, the load of `*loc` at `valueType`, the warm comparison,
the cast of the loaded value and the release of the parameter blocks. -/
structure Clight1TypedWarmExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (valueType : Clight.CType)
    (slotValue cellValue initValue stateValue comparisonValue slotContent resultValue :
      model.Value)
    (initialMemory bodyMemory finalMemory : model.Memory)
    extends Clight1CellStateExecution model ids cellValue stateValue comparisonValue bodyMemory :
      Type where
  entry :
    functionEntry (clight1TypedFunction ids valueType) [slotValue, cellValue, initValue]
      initialMemory locals temps bodyMemory
  slotParameter :
    LocalRead model locals bodyMemory ids.slotParameter (ToClight.pointerType valueType) slotValue
  slotBlock : model.Block
  slotOffset : model.Offset
  slotValue_eq : slotValue = model.pointerValue slotBlock slotOffset
  slotLoad :
    model.dereference valueType bodyMemory slotBlock slotOffset model.fullBitfield slotContent
  warm : model.boolValue comparisonValue signedIntType bodyMemory = some true
  returnCast : model.cast slotContent valueType valueType bodyMemory = some resultValue
  freeLocals : model.freeLocals (model.blocksOfLocals locals) bodyMemory finalMemory

section Clight1TypedWarm

variable
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {valueType : Clight.CType}
    {slotValue cellValue initValue stateValue comparisonValue slotContent resultValue :
      model.Value}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (execution :
      Clight1TypedWarmExecution model functionEntry ids valueType slotValue cellValue initValue
        stateValue comparisonValue slotContent resultValue initialMemory bodyMemory finalMemory)

include execution in
/-- The Clight1 `*loc` at `valueType` evaluates to the loaded slot content. -/
theorem Clight1TypedWarmExecution.slotEvaluation :
    ClightSemantics.EvalExpr model execution.locals execution.temps bodyMemory
      (clight1TypedSlotRead ids valueType) slotContent := by
  have slotEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps bodyMemory
        (clight1TypedSlotArgument ids valueType)
        (model.pointerValue execution.slotBlock execution.slotOffset) := by
    rw [← execution.slotValue_eq]
    exact execution.slotParameter.evaluation
  exact .lvalue (.dereference slotEvaluation) execution.slotLoad

include execution in
/-- On a warm cell, a call of the Clight1 once function whose slot has the type `valueType`
returns to the caller with the content of `*loc` (cast to `valueType`) in the result temporary,
in the memory after the release of the parameter blocks; the cold path is not called. -/
theorem Clight1TypedWarmExecution.steps
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (clight1TypedFunction ids valueType)) [slotValue, cellValue, initValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        initialMemory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace]
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) finalMemory) := by
  clight_steps [execution.entry, execution.conditionEvaluation, execution.warm,
    execution.slotEvaluation, execution.returnCast, execution.freeLocals]

end Clight1TypedWarm

end CertiLean.EmitC.OnceExecution

/-!
## The scalar once reads

The once reads `lean_uint8_once` to `lean_float_once` of `lean.h` (lines 3828-3889) whose
functions a lowered unit defines as `OnceHeaderClight.clight1TypedFunction` at the type of their
slot (`ToClight.onceDefinitions`; their kinds are `OnceHeaderClight.ScalarOnceKind` of
`Runtime/Header/OnceCell.lean`): `OnceHeaderClight.scalarIdentifiers`, the identifiers of
`lean_obj_once` with the functions of the read. Their cells are those of `lean_obj_once`
(`lean_once_cell_t`, lines 3812-3817): the state word at offset 0 and the lock word at offset 4.
-/

namespace CertiLean.EmitC.OnceHeaderClight

/-- The identifiers of the scalar once read `kind`: those of `lean_obj_once` (`identifiers`: the
cell, the parameters `loc`, `tok` and `init`, and the temporary `_t'1`), with the functions
`kind.onceName` and `kind.onceColdName`. -/
def scalarIdentifiers (context : ToClight.Context) (kind : ScalarOnceKind) :
    ToClight.Result Identifiers := do
  let ids ← identifiers context
  let some once := context.identifier kind.onceName
    | throw (.missingIdentifier kind.onceName)
  let some onceCold := context.identifier kind.onceColdName
    | throw (.missingIdentifier kind.onceColdName)
  pure { ids with once := once, onceCold := onceCold }

end CertiLean.EmitC.OnceHeaderClight
