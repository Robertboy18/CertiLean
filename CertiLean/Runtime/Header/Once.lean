/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Semantics.StepTactic
public import CertiLean.Runtime.Header.OnceCell

/-!
# The Clight of `lean_obj_once`

For an object-valued closed term `c` that is not a simple ground declaration, Lean 4.37's
C emitter uses `lean_obj_once(&c, &c_once, _init_c)`. Its `lean.h` (lines 3821-3826) defines

```c
static inline lean_object* lean_obj_once(lean_object** loc, lean_once_cell_t* tok,
    lean_object* (*init)(void)) {
    if (LEAN_LIKELY(tok->state == 1)) {
        return *loc;
    }
    return lean_obj_once_cold(loc, tok, init);
}
```

and declares `lean_obj_once_cold`, which is defined in `object.cpp` of the runtime library. This
module records the Clight function that CompCert 3.18 makes of that definition, parametric in the
identifiers (`onceFunction`), and the Clight type of the external `lean_obj_once_cold`
(`onceFunctionType`, the type of `lean_obj_once`). The definitions follow
`ccomp -dclight` and `clightgen` of the C source with `LEAN_LIKELY(x)` defined as `(x)`, its
definition when neither `__GNUC__` nor `__clang__` is defined (`lean.h`, line 84), as under
CompCert. CompCert's `SimplExpr` gives the result of the cold call the fresh temporary `_t'1`
(`callTemporary`) and returns it. The read of `tok->state` is a plain 32-bit load: CompCert's
`stdatomic.h` used with CompCert defines `_Atomic(type)` as
`type`.

`clightgen` exports the function after `SimplLocals`, which turns the parameters into
temporaries. The backend theorem starts at Clight1, before that pass, where `Clight1FunctionEntry`
allocates the parameters in memory: `clight1Function` is the function of `ccomp -dclight`, with the
reads of `loc`, `tok` and `init` from their blocks, and the temporary `_t'1` of `SimplExpr` kept.
`identifiers` resolves the identifiers through the frontend map, and `ToClight.onceDefinitions`
adds `clight1Function` to the header definitions of every unit that defines a once cell; every
header build declares `lean_obj_once_cold` (`RuntimeHeaderClight.onceColdSpec`).

`OnceExecution.WarmBodyExecution.steps` runs the body in an arbitrary Clight model when `tok->state`
reads a value equal to `1`: the call returns the value loaded from `*loc`, cast to `lean_object *`,
in the memory of the call.
-/

@[expose] public section

namespace CertiLean.EmitC.OnceHeaderClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

export CertiLean.EmitC.ScalarClight (signedIntType one)

/-- The identifiers of `lean_obj_once`: the `lean_object` composite, the once-cell composite and
its members, the three parameters `loc`, `tok` and `init`, the function, the external
`lean_obj_once_cold`, and the temporary `_t'1` that receives the result of the cold call. -/
structure Identifiers where
  objectComposite : Clight.Ident
  cell : OnceCellClight.Identifiers
  slotParameter : Clight.Ident
  cellParameter : Clight.Ident
  initParameter : Clight.Ident
  once : Clight.Ident
  onceCold : Clight.Ident
  callTemporary : Clight.Ident

/-- The name of `lean_obj_once` in `lean.h`. -/
def onceName : String :=
  "lean_obj_once"

/-- The name of `lean_obj_once_cold` in `lean.h`. -/
def onceColdName : String :=
  "lean_obj_once_cold"

/-- `_t'1`, the name CompCert's `SimplExpr` gives the temporary of the cold call; no C identifier
contains `'`. -/
def callTemporaryName : String :=
  "_t'1"

/-- Resolve the identifiers of `lean_obj_once` through the frontend map: the `lean_object` and
once-cell composites, the parameters `loc`, `tok` and `init` of `lean.h`, the two functions, and
the temporary `_t'1` (`callTemporaryName`) of the cold call. -/
def identifiers (context : ToClight.Context) : ToClight.Result Identifiers := do
  let some objectComposite := context.identifier "lean_object"
    | throw (.missingIdentifier "lean_object")
  let cell ← OnceCellClight.identifiers context
  let some slotParameter := context.identifier "loc"
    | throw (.missingIdentifier "loc")
  let some cellParameter := context.identifier "tok"
    | throw (.missingIdentifier "tok")
  let some initParameter := context.identifier "init"
    | throw (.missingIdentifier "init")
  let some once := context.identifier onceName
    | throw (.missingIdentifier onceName)
  let some onceCold := context.identifier onceColdName
    | throw (.missingIdentifier onceColdName)
  let some callTemporary := context.identifier callTemporaryName
    | throw (.missingIdentifier callTemporaryName)
  pure ⟨objectComposite, cell, slotParameter, cellParameter, initParameter, once, onceCold,
    callTemporary⟩

/-- `lean_object *`. -/
def objectPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (.struct ids.objectComposite Clight.noAttr) Clight.noAttr

/-- `lean_object **`, the type of `loc`. -/
def slotPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (objectPointerType ids) Clight.noAttr

/-- `lean_once_cell_t *`, the type of `tok`. -/
def cellPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (OnceCellClight.type ids.cell) Clight.noAttr

/-- `lean_object *(void)`, the type of the initializer `_init_c`. -/
def initFunctionType (ids : Identifiers) : Clight.CType :=
  .function [] (objectPointerType ids) Clight.defaultCallingConvention

/-- `lean_object *(*)(void)`, the type of `init`. -/
def initPointerType (ids : Identifiers) : Clight.CType :=
  .pointer (initFunctionType ids) Clight.noAttr

/-- The parameter types of `lean_obj_once` and of `lean_obj_once_cold`. -/
def parameterTypes (ids : Identifiers) : List Clight.CType :=
  [slotPointerType ids, cellPointerType ids, initPointerType ids]

/-- The Clight type of `lean_obj_once` and of `lean_obj_once_cold`. -/
def onceFunctionType (ids : Identifiers) : Clight.CType :=
  .function (parameterTypes ids) (objectPointerType ids) Clight.defaultCallingConvention

/-- The parameter `loc` as a `lean_object **` temporary, as `onceFunction` reads it. -/
def slotArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.slotParameter (slotPointerType ids)

/-- The parameter `tok` as a `lean_once_cell_t *` temporary, as `onceFunction` reads it. -/
def cellArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.cellParameter (cellPointerType ids)

/-- The parameter `init` as a `lean_object *(*)(void)` temporary, as `onceFunction` reads it. -/
def initArgument (ids : Identifiers) : Clight.Expr :=
  .tempVariable ids.initParameter (initPointerType ids)

/-- `tok->state`. -/
def stateRead (ids : Identifiers) : Clight.Expr :=
  .field (.dereference (cellArgument ids) (OnceCellClight.type ids.cell)) ids.cell.state
    signedIntType

/-- `tok->state == 1`. -/
def warmCondition (ids : Identifiers) : Clight.Expr :=
  .binary .equal (stateRead ids) one signedIntType

/-- `*loc`. -/
def slotRead (ids : Identifiers) : Clight.Expr :=
  .dereference (slotArgument ids) (objectPointerType ids)

/-- `_t'1 = lean_obj_once_cold(loc, tok, init);`. -/
def coldCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary) (.variable ids.onceCold (onceFunctionType ids))
    [slotArgument ids, cellArgument ids, initArgument ids]

/-- The Clight function CompCert 3.18 makes of `lean_obj_once`:
`if (tok->state == 1) return *loc; _t'1 = lean_obj_once_cold(loc, tok, init); return _t'1;`. -/
def onceFunction (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.slotParameter, slotPointerType ids), (ids.cellParameter, cellPointerType ids),
    (ids.initParameter, initPointerType ids)]
  variables := []
  temporaries := [(ids.callTemporary, objectPointerType ids)]
  body :=
    .sequence
      (.ifThenElse (warmCondition ids) (.return (some (slotRead ids))) .skip)
      (.sequence (coldCall ids)
        (.return (some (.tempVariable ids.callTemporary (objectPointerType ids)))))

/-- `lean_obj_once` has the type of `lean_obj_once_cold`. -/
theorem onceFunction_type (ids : Identifiers) :
    ClightSemantics.functionType (onceFunction ids) = onceFunctionType ids := by
  rfl

/-- The Clight1 read of the parameter `loc`, from its memory block. -/
def clight1SlotArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.slotParameter (slotPointerType ids)

/-- The Clight1 read of the parameter `tok`, from its memory block. -/
def clight1CellArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.cellParameter (cellPointerType ids)

/-- The Clight1 read of the parameter `init`, from its memory block. -/
def clight1InitArgument (ids : Identifiers) : Clight.Expr :=
  .variable ids.initParameter (initPointerType ids)

/-- The Clight1 `tok->state`. -/
def clight1StateRead (ids : Identifiers) : Clight.Expr :=
  .field (.dereference (clight1CellArgument ids) (OnceCellClight.type ids.cell)) ids.cell.state
    signedIntType

/-- The Clight1 `tok->state == 1`. -/
def clight1WarmCondition (ids : Identifiers) : Clight.Expr :=
  .binary .equal (clight1StateRead ids) one signedIntType

/-- The Clight1 `*loc`. -/
def clight1SlotRead (ids : Identifiers) : Clight.Expr :=
  .dereference (clight1SlotArgument ids) (objectPointerType ids)

/-- The Clight1 `_t'1 = lean_obj_once_cold(loc, tok, init);`. -/
def clight1ColdCall (ids : Identifiers) : Clight.Statement :=
  .call (some ids.callTemporary) (.variable ids.onceCold (onceFunctionType ids))
    [clight1SlotArgument ids, clight1CellArgument ids, clight1InitArgument ids]

/-- The Clight1 function of `lean_obj_once` (`ccomp -dclight`, before `SimplLocals`): the function
`onceFunction` with the parameters `loc`, `tok` and `init` read from their memory blocks; the
temporary `_t'1` of the cold call is a temporary of `SimplExpr` and stays one. -/
def clight1Function (ids : Identifiers) : Clight.Function where
  returnType := objectPointerType ids
  callingConvention := Clight.defaultCallingConvention
  parameters := [(ids.slotParameter, slotPointerType ids), (ids.cellParameter, cellPointerType ids),
    (ids.initParameter, initPointerType ids)]
  variables := []
  temporaries := [(ids.callTemporary, objectPointerType ids)]
  body :=
    .sequence
      (.ifThenElse (clight1WarmCondition ids) (.return (some (clight1SlotRead ids))) .skip)
      (.sequence (clight1ColdCall ids)
        (.return (some (.tempVariable ids.callTemporary (objectPointerType ids)))))

/-- The Clight1 function of `lean_obj_once` has the type of `lean_obj_once_cold`. -/
theorem clight1Function_type (ids : Identifiers) :
    ClightSemantics.functionType (clight1Function ids) = onceFunctionType ids := by
  rfl

end CertiLean.EmitC.OnceHeaderClight

namespace CertiLean.EmitC.OnceExecution

open CertiLean.CompCert.V318
open CertiLean.EmitC
open OnceHeaderClight

/-- Target-model resources for the warm path of `lean_obj_once(loc, tok, init)`: the entry of the
function, the parameters `loc` and `tok` as pointers, the load of `tok->state` and its comparison
with `1` deciding `true`, the load of `*loc`, the cast of that value to the return type, and the
release of the (empty) local blocks. -/
structure WarmBodyExecution
    (model : ClightSemantics.Model)
    (functionEntry : ClightSemantics.FunctionEntry model)
    (ids : Identifiers)
    (slotValue cellValue initValue stateValue comparisonValue slotContent resultValue :
      model.Value)
    (memory : model.Memory) : Type where
  locals : ClightSemantics.LocalEnvironment model
  temps : ClightSemantics.TempEnvironment model
  entry :
    functionEntry (onceFunction ids) [slotValue, cellValue, initValue] memory locals temps memory
  slotParameter : temps ids.slotParameter = some slotValue
  cellParameter : temps ids.cellParameter = some cellValue
  slotBlock : model.Block
  slotOffset : model.Offset
  slotValue_eq : slotValue = model.pointerValue slotBlock slotOffset
  slotLoad :
    model.dereference (objectPointerType ids) memory slotBlock slotOffset model.fullBitfield
      slotContent
  cellBlock : model.Block
  cellOffset : model.Offset
  cellValue_eq : cellValue = model.pointerValue cellBlock cellOffset
  cellByReference :
    model.dereference (OnceCellClight.type ids.cell) memory cellBlock cellOffset
      model.fullBitfield (model.pointerValue cellBlock cellOffset)
  stateDelta : model.Offset
  stateBitfield : model.Bitfield
  stateOffset :
    model.structFieldOffset ids.cell.composite ids.cell.state = some (stateDelta, stateBitfield)
  stateLoad :
    model.dereference signedIntType memory cellBlock (model.addOffset cellOffset stateDelta)
      stateBitfield stateValue
  comparison :
    model.binary .equal stateValue signedIntType (model.intValue (UInt32.ofNat 1))
        signedIntType memory =
      some comparisonValue
  warm : model.boolValue comparisonValue signedIntType memory = some true
  returnCast :
    model.cast slotContent (objectPointerType ids) (objectPointerType ids) memory =
      some resultValue
  freeLocals : model.freeLocals (model.blocksOfLocals locals) memory memory

/-- `tok->state` evaluates to the loaded state. -/
theorem WarmBodyExecution.stateEvaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {slotValue cellValue initValue stateValue comparisonValue slotContent resultValue :
      model.Value}
    {memory : model.Memory}
    (execution :
      WarmBodyExecution model functionEntry ids slotValue cellValue initValue stateValue
        comparisonValue slotContent resultValue memory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps memory (stateRead ids)
      stateValue := by
  have cellEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps memory (cellArgument ids)
        (model.pointerValue execution.cellBlock execution.cellOffset) := by
    apply ClightSemantics.EvalExpr.temp
    simpa [execution.cellValue_eq] using execution.cellParameter
  have cellDereference :
      ClightSemantics.EvalExpr model execution.locals execution.temps memory
        (.dereference (cellArgument ids) (OnceCellClight.type ids.cell))
        (model.pointerValue execution.cellBlock execution.cellOffset) :=
    .lvalue (.dereference cellEvaluation) execution.cellByReference
  exact .lvalue (.structField cellDereference rfl execution.stateOffset) execution.stateLoad

/-- `tok->state == 1` evaluates to the comparison value. -/
theorem WarmBodyExecution.conditionEvaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {slotValue cellValue initValue stateValue comparisonValue slotContent resultValue :
      model.Value}
    {memory : model.Memory}
    (execution :
      WarmBodyExecution model functionEntry ids slotValue cellValue initValue stateValue
        comparisonValue slotContent resultValue memory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps memory (warmCondition ids)
      comparisonValue :=
  .binary execution.stateEvaluation .constInt execution.comparison

/-- `*loc` evaluates to the loaded slot content. -/
theorem WarmBodyExecution.slotEvaluation
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {slotValue cellValue initValue stateValue comparisonValue slotContent resultValue :
      model.Value}
    {memory : model.Memory}
    (execution :
      WarmBodyExecution model functionEntry ids slotValue cellValue initValue stateValue
        comparisonValue slotContent resultValue memory) :
    ClightSemantics.EvalExpr model execution.locals execution.temps memory (slotRead ids)
      slotContent := by
  have slotEvaluation :
      ClightSemantics.EvalExpr model execution.locals execution.temps memory (slotArgument ids)
        (model.pointerValue execution.slotBlock execution.slotOffset) := by
    apply ClightSemantics.EvalExpr.temp
    simpa [execution.slotValue_eq] using execution.slotParameter
  exact .lvalue (.dereference slotEvaluation) execution.slotLoad

/-- On a warm cell, a call of `lean_obj_once(loc, tok, init)` returns to the caller with the
content of `*loc` (cast to `lean_object *`) in the result temporary and the memory of the call
unchanged; `lean_obj_once_cold` is not called. -/
theorem WarmBodyExecution.steps
    {model : ClightSemantics.Model}
    {functionEntry : ClightSemantics.FunctionEntry model}
    {ids : Identifiers}
    {slotValue cellValue initValue stateValue comparisonValue slotContent resultValue :
      model.Value}
    {memory : model.Memory}
    (execution :
      WarmBodyExecution model functionEntry ids slotValue cellValue initValue stateValue
        comparisonValue slotContent resultValue memory)
    (caller : Clight.Function)
    (result : Clight.Ident)
    (callerLocals : ClightSemantics.LocalEnvironment model)
    (callerTemps : ClightSemantics.TempEnvironment model)
    (continuation : ClightSemantics.Continuation model) :
    ClightSemantics.Steps model functionEntry
      (.calling (.internal (onceFunction ids)) [slotValue, cellValue, initValue]
        (.call (some result) caller callerLocals callerTemps continuation)
        memory)
      [model.emptyTrace, model.emptyTrace, model.emptyTrace, model.emptyTrace,
        model.emptyTrace]
      (.executing caller .skip continuation callerLocals
        (callerTemps.set result resultValue) memory) := by
  clight_steps [execution.entry, execution.conditionEvaluation, execution.warm,
    execution.slotEvaluation, execution.returnCast, execution.freeLocals]

end CertiLean.EmitC.OnceExecution
