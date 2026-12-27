/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.NatCompare

/-!
# The executions of `lean_nat_to_int`

The executions of the CompCert 3.18 Clight1 body `clight1NatToIntFunction` of
`Runtime.Header.Inline.Nat.ToIntDefinitions`: `lean_nat_to_int` (lean.h:1977-1987), the Lean
4.37.0 runtime-header function behind the extern `Int.ofNat`. `sliceIdentifiers` numbers the
identifiers of the C function; they are separated
(`sliceIdentifiers_separated`). In any Clight
model, from the call state on the argument `x` to the caller's `skip`, with traces that do not
depend on the caller frame:

* `clight1_natToInt_heap_steps`: `lean_is_scalar(x)` answers false, and the function returns
  `x`;
* `clight1_natToInt_scalar_steps`: `lean_is_scalar(x)` answers true, `lean_unbox(x)`, a call of any
  function of its type, is stored into the local `v`, `sizeof(void *) == 8` holds, and either the read of `v` is at most
  the `int` `2147483647` (`INT_MAX`) and the function returns `x`, or it is above it and the
  function returns the result of the external `lean_big_size_t_to_int` on the read of `v`, in
  the memory that external call leaves.

Each theorem takes the facts of its branch as premises: the parameter and local reads and
casts, the classification and function values of the callees, the external calls of
`lean_is_scalar` and `lean_big_size_t_to_int`, the run of the call of `lean_unbox`, the store into
`v`, and the deallocation of the locals. The 32-bit branch of `LEAN_MAX_SMALL_INT` (`sizeof(void *) != 8`)
is not executed.
-/

@[expose] public section

namespace CertiLean.EmitC.NatToIntClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The identifiers `1` to `9`, in the order of the fields. -/
def sliceIdentifiers : Identifiers where
  isScalar := .one
  unbox := .bit0 .one
  big := .bit1 .one
  argument := .bit0 (.bit0 .one)
  value := .bit1 (.bit0 .one)
  unboxTemporary := .bit0 (.bit1 .one)
  bigTemporary := .bit1 (.bit1 .one)
  boundTemporary := .bit0 (.bit0 (.bit0 .one))
  isScalarTemporary := .bit1 (.bit0 (.bit0 .one))

/-- At `sliceIdentifiers`, the parameter and the local `v` differ from each other and from the
four temporaries (`Identifiers.Separated`), by decision. -/
theorem sliceIdentifiers_separated : sliceIdentifiers.Separated := by
  constructor <;> decide

section Steps

open ClightSemantics

/--
The heap branch of the Clight1 `lean_nat_to_int` in any Clight model: `lean_is_scalar` answers
a false `uint8_t` on `x`, and the function returns `x` and frees its locals.
-/
theorem clight1_natToInt_heap_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer : Clight.CType} {ids : Identifiers} {x answer isScalarValue : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1NatToIntFunction pointer ids) [x] initialMemory locals temps
        bodyMemory)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable ids.argument pointer) x)
    (argumentCast : model.cast x pointer pointer bodyMemory = some x)
    (classifyIsScalar :
      model.classifyFunction (NatCompareClight.isScalarType pointer) =
        some ([pointer], uint8Type, Clight.defaultCallingConvention))
    (evalIsScalar : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.isScalar (NatCompareClight.isScalarType pointer)) isScalarValue)
    (findIsScalar :
      model.findFunction isScalarValue = some (AdaptedHeader.isScalarFundef pointer))
    (isScalarCall : NatCompareClight.IsScalarAnswer model bodyMemory x answer)
    (heap : model.boolValue answer uint8Type bodyMemory = some false)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) bodyMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (clight1NatToIntFunction pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target x)
          finalMemory) := by
  have body := clight1NatToIntFunction_body pointer ids
  rw [natToIntStatement, returnArgument] at body
  have isScalarArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.argument pointer] [pointer]
        [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have isScalarSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) isScalarCall function
    ids.isScalarTemporary
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, isScalarArgument,
    isScalarSteps, heap, argument, argumentCast, freeLocals]

/--
The scalar branch of the Clight1 `lean_nat_to_int` in any Clight model: `lean_is_scalar`
answers a true `uint8_t` on `x`; the function `unboxFundef` found at `lean_unbox` has the type of
`lean_unbox` and its call on `[x]` runs from every caller frame back to the caller with `unboxed` in
the call's temporary, in `unboxMemory`, by the traces `unboxTraces` (`unboxSteps`); its cast `stored`
is assigned to the local `v` at `block`, which leaves `storedMemory`; `sizeof(void *) == 8` holds and `_t'3` is the
`int` cast `bound` of `2147483647`; `test` is the comparison of the read `loaded` of `v` with
`bound`. Then (`branch`) either `test` is true, and the function returns `x` from
`storedMemory`; or `test` is false, and the external `bigExternal` found at
`lean_big_size_t_to_int` returns `result` on `[loaded]`, leaving `returnMemory`, and the
function returns `result`. The function frees its locals from `returnMemory`.
-/
theorem clight1_natToInt_scalar_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer : Clight.CType} {ids : Identifiers}
    {unboxFundef : Clight.Fundef} {bigExternal : Clight.ExternalFunction}
    {x answer isScalarValue unboxValue unboxed stored wordSize bound loaded test
      result : model.Value}
    {block : model.Block} {unboxTraces : List model.Trace}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory unboxMemory storedMemory returnMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1NatToIntFunction pointer ids) [x] initialMemory locals temps
        bodyMemory)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable ids.argument pointer) x)
    (argumentCast : model.cast x pointer pointer bodyMemory = some x)
    (classifyIsScalar :
      model.classifyFunction (NatCompareClight.isScalarType pointer) =
        some ([pointer], uint8Type, Clight.defaultCallingConvention))
    (evalIsScalar : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.isScalar (NatCompareClight.isScalarType pointer)) isScalarValue)
    (findIsScalar :
      model.findFunction isScalarValue = some (AdaptedHeader.isScalarFundef pointer))
    (isScalarCall : NatCompareClight.IsScalarAnswer model bodyMemory x answer)
    (scalar : model.boolValue answer uint8Type bodyMemory = some true)
    (classifyUnbox :
      model.classifyFunction (NatCompareClight.unboxType pointer) =
        some ([pointer], uint64Type, Clight.defaultCallingConvention))
    (evalUnbox : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) unboxValue)
    (findUnbox : model.findFunction unboxValue = some unboxFundef)
    (unboxFundefType :
      fundefType unboxFundef = .function [pointer] uint64Type Clight.defaultCallingConvention)
    (unboxSteps : ∀ (function : Clight.Function) (target : Clight.Ident)
      (locals : LocalEnvironment model) (temps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling unboxFundef [x] (.call (some target) function locals temps continuation)
          bodyMemory)
        unboxTraces
        (.executing function .skip continuation locals (temps.set target unboxed) unboxMemory))
    (valueBlock : locals ids.value = some (block, uint64Type))
    (storeCast : model.cast unboxed uint64Type uint64Type unboxMemory = some stored)
    (store :
      model.assign uint64Type unboxMemory block model.zeroOffset model.fullBitfield stored
        storedMemory)
    (wordSizeComparison :
      model.binary .equal (model.sizeValue (model.sizeOf (.pointer .void Clight.noAttr)))
          uint64Type (model.intValue (UInt32.ofNat 8)) signedIntType storedMemory =
        some wordSize)
    (wordSizeTrue : model.boolValue wordSize signedIntType storedMemory = some true)
    (boundCast :
      model.cast (model.intValue (UInt32.ofNat 2147483647)) signedIntType signedIntType
        storedMemory = some bound)
    (valueRead : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory (.variable ids.value uint64Type) loaded)
    (compare :
      model.binary .lessEqual loaded uint64Type bound signedIntType storedMemory = some test)
    (branch :
      (model.boolValue test signedIntType storedMemory = some true ∧ result = x ∧
        returnMemory = storedMemory ∧
        ∀ temps : TempEnvironment model,
          EvalExpr model locals temps storedMemory (.variable ids.argument pointer) x) ∨
      (model.boolValue test signedIntType storedMemory = some false ∧
        model.classifyFunction (bigType pointer) =
          some ([uint64Type], pointer, Clight.defaultCallingConvention) ∧
        (∃ bigValue : model.Value,
          (∀ temps : TempEnvironment model,
            EvalExpr model locals temps storedMemory (.variable ids.big (bigType pointer))
              bigValue) ∧
          model.findFunction bigValue = some (bigFundef pointer bigExternal)) ∧
        model.cast loaded uint64Type uint64Type storedMemory = some loaded ∧
        ∃ trace, model.externalCall bigExternal [loaded] storedMemory trace result returnMemory))
    (returnCast : model.cast result pointer pointer returnMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) returnMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (clight1NatToIntFunction pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) := by
  have body := clight1NatToIntFunction_body pointer ids
  rw [natToIntStatement, boundStatement, returnArgument] at body
  have isScalarArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.argument pointer] [pointer]
        [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have isScalarSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) isScalarCall function
    ids.isScalarTemporary
  have valueLocation : ∀ temps : TempEnvironment model,
      EvalLValue model locals temps unboxMemory (.variable ids.value uint64Type) block
        model.zeroOffset model.fullBitfield :=
    fun _ => .local valueBlock
  have storedEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.unboxTemporary unboxed) unboxMemory
        (.tempVariable ids.unboxTemporary uint64Type) unboxed :=
    fun _ => CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self
  have wordSizeEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory NatCompareClight.wordSizeTest wordSize :=
    fun _ => .binary .sizeOf .constInt wordSizeComparison
  have boundEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory (.cast intMaximum signedIntType) bound :=
    fun _ => .cast .constInt boundCast
  have compareEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.boundTemporary bound) storedMemory
        (.binary .lessEqual (.variable ids.value uint64Type)
          (.tempVariable ids.boundTemporary signedIntType) signedIntType) test :=
    fun _ => .binary (valueRead _) CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self
      compare
  rcases branch with ⟨small, rfl, rfl, argumentAgain⟩ |
    ⟨big, classifyBig, ⟨bigValue, evalBig, findBig⟩, loadedCast, trace, bigCall⟩
  · apply Exists.intro
    intro caller target callerLocals callerTemps continuation
    clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, isScalarArgument,
      isScalarSteps, scalar, classifyUnbox, evalUnbox, findUnbox, unboxFundefType, unboxSteps,
      valueLocation, storedEval, storeCast, store, wordSizeEval, wordSizeTrue, boundEval, compareEval,
      small, argumentAgain, returnCast, freeLocals]
  · have bigArgument : ∀ temps : TempEnvironment model,
        EvalExprList model locals temps storedMemory [.variable ids.value uint64Type]
          [uint64Type] [loaded] :=
      fun temps => .cons (valueRead temps) loadedCast .nil
    have bigSteps : ∀ (function : Clight.Function) (target : Clight.Ident)
        (locals : LocalEnvironment model) (temps : TempEnvironment model)
        (continuation : Continuation model),
        Steps model functionEntry
          (.calling (bigFundef pointer bigExternal) [loaded]
            (.call (some target) function locals temps continuation) storedMemory)
          [trace, model.emptyTrace]
          (.executing function .skip continuation locals (temps.set target result)
            returnMemory) :=
      fun _ _ _ _ _ => .cons (.externalFunction bigCall) (.cons .returnState (.refl _))
    apply Exists.intro
    intro caller target callerLocals callerTemps continuation
    clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, isScalarArgument,
      isScalarSteps, scalar, classifyUnbox, evalUnbox, findUnbox, unboxFundefType, unboxSteps,
      valueLocation, storedEval, storeCast, store, wordSizeEval, wordSizeTrue, boundEval, compareEval,
      big, classifyBig, evalBig, findBig, bigArgument, bigSteps, returnCast, freeLocals]

end Steps

end CertiLean.EmitC.NatToIntClight
