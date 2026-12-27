/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Inline.Nat.AbsDefinitions
public import CertiLean.Runtime.Header.NatCompare

/-!
# The executions of `lean_int_to_nat`

The executions of the CompCert 3.18 Clight1 body `NatAbsClight.toNatFunction` of
`Runtime.Header.Inline.Nat.AbsDefinitions`: `lean_int_to_nat` (lean.h:2204-2211), which
`lean_nat_abs` calls on both of its branches. In any Clight model, from the call state on the
argument `x` to the caller's `skip`, with traces that do not depend on the caller frame:

* `clight1_intToNat_scalar_steps`: `lean_is_scalar(x)` answers true, and the function returns
  `x` itself;
* `clight1_intToNat_heap_steps`: `lean_is_scalar(x)` answers false, and the function returns the
  result of the external `lean_big_int_to_nat` on `x`, in the memory that call leaves.

Each theorem takes the facts of its branch as premises: the parameter read and cast, the
classification and function value of `lean_is_scalar` and its answer, on the heap branch those
of `lean_big_int_to_nat` and its external call, and the deallocation of the locals.
-/

@[expose] public section

namespace CertiLean.EmitC.NatAbsClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open CertiLean.EmitC.IntArithClight (unaryType)
open CertiLean.EmitC.OfNatClight (decType)

section Steps

open ClightSemantics

/--
The scalar branch of the Clight1 `lean_int_to_nat` in any Clight model: `lean_is_scalar`
answers a true `uint8_t` on `x`, and the function returns `x` and frees its locals.
-/
theorem clight1_intToNat_scalar_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer : Clight.CType} {ids : Identifiers} {x answer isScalarValue : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (entry :
      functionEntry (toNatFunction pointer ids) [x] initialMemory locals temps bodyMemory)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable ids.toNatArgument pointer) x)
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
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) bodyMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (toNatFunction pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target x)
          finalMemory) := by
  have body := toNatFunction_body pointer ids
  rw [toNatStatement, NatToIntClight.returnArgument] at body
  have isScalarArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.toNatArgument pointer] [pointer]
        [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have isScalarSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) isScalarCall function
    ids.isScalarTemporary
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, isScalarArgument,
    isScalarSteps, scalar, argument, argumentCast, freeLocals]

/--
The heap branch of the Clight1 `lean_int_to_nat` in any Clight model: `lean_is_scalar` answers
a false `uint8_t` on `x`, the external `bigExternal` found at `lean_big_int_to_nat` returns
`result` on `[x]`, leaving `returnMemory`, and the function returns `result` and frees its locals.
-/
theorem clight1_intToNat_heap_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer : Clight.CType} {ids : Identifiers} {bigExternal : Clight.ExternalFunction}
    {x answer isScalarValue bigValue result : model.Value} {trace : model.Trace}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory returnMemory finalMemory : model.Memory}
    (entry :
      functionEntry (toNatFunction pointer ids) [x] initialMemory locals temps bodyMemory)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable ids.toNatArgument pointer) x)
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
    (classifyBig :
      model.classifyFunction (unaryType pointer) =
        some ([pointer], pointer, Clight.defaultCallingConvention))
    (evalBig : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable ids.big (unaryType pointer)) bigValue)
    (findBig : model.findFunction bigValue = some (bigFundef pointer bigExternal))
    (bigCall : model.externalCall bigExternal [x] bodyMemory trace result returnMemory)
    (returnCast : model.cast result pointer pointer returnMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) returnMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (toNatFunction pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) := by
  have body := toNatFunction_body pointer ids
  rw [toNatStatement, NatToIntClight.returnArgument, IntArithClight.returnCall] at body
  have isScalarArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.toNatArgument pointer] [pointer]
        [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have isScalarSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) isScalarCall function
    ids.isScalarTemporary
  have bigSteps : ∀ (function : Clight.Function) (target : Clight.Ident)
      (locals : LocalEnvironment model) (temps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (bigFundef pointer bigExternal) [x]
          (.call (some target) function locals temps continuation) bodyMemory)
        [trace, model.emptyTrace]
        (.executing function .skip continuation locals (temps.set target result)
          returnMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction bigCall) (.cons .returnState (.refl _))
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, isScalarArgument,
    isScalarSteps, heap, classifyBig, evalBig, findBig, bigSteps, returnCast, freeLocals]

/--
The negative branch of the Clight1 `lean_nat_abs` in any Clight model, for every function found
at each callee: `lean_box(0)` returns `zero`, leaving `boxMemory`, `lean_int_lt(x, zero)` returns
`less`, leaving `lessMemory`, and `less` is true; `lean_int_neg(x)` returns `negated`, leaving
`negMemory`, and `lean_int_to_nat(negated)` returns `result`, leaving `returnMemory`. Then the
function returns `result` and frees its locals. Each callee's run is a premise (`boxSteps`,
`lessSteps`, `negSteps`, `toNatSteps`) from its call state to the caller's `skip`, for every caller
frame.
-/
theorem clight1_natAbs_negative_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer : Clight.CType} {ids : Identifiers}
    {boxFundef lessFundef negFundef toNatFundef : Clight.Fundef}
    {x zeroArgument zero less negated result boxValue lessValue negValue toNatValue : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory boxMemory lessMemory negMemory returnMemory finalMemory :
      model.Memory}
    (entry : functionEntry (function pointer ids) [x] initialMemory locals temps bodyMemory)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps boxMemory (.variable ids.argument pointer) x)
    (argumentCast : model.cast x pointer pointer boxMemory = some x)
    (classifyBox :
      model.classifyFunction (NatToIntClight.bigType pointer) =
        some ([uint64Type], pointer, Clight.defaultCallingConvention))
    (evalBox : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.box (NatToIntClight.bigType pointer)) boxValue)
    (findBox : model.findFunction boxValue = some boxFundef)
    (boxSignature : fundefType boxFundef = .function [uint64Type] pointer
      Clight.defaultCallingConvention)
    (zeroCast :
      model.cast (model.intValue (UInt32.ofNat 0)) signedIntType uint64Type bodyMemory =
        some zeroArgument)
    (boxSteps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling boxFundef [zeroArgument]
          (.call (some target) caller callerLocals callerTemps continuation) bodyMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target zero)
          boxMemory))
    (classifyLess :
      model.classifyFunction (NatCompareClight.binaryType pointer boolType) =
        some ([pointer, pointer], boolType, Clight.defaultCallingConvention))
    (evalLess : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps boxMemory
        (.variable ids.intLt (NatCompareClight.binaryType pointer boolType)) lessValue)
    (findLess : model.findFunction lessValue = some lessFundef)
    (lessSignature : fundefType lessFundef = .function [pointer, pointer] boolType
      Clight.defaultCallingConvention)
    (zeroPointerCast : model.cast zero pointer pointer boxMemory = some zero)
    (lessSteps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling lessFundef [x, zero]
          (.call (some target) caller callerLocals callerTemps continuation) boxMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target less)
          lessMemory))
    (negative : model.boolValue less boolType lessMemory = some true)
    (classifyUnary :
      model.classifyFunction (unaryType pointer) =
        some ([pointer], pointer, Clight.defaultCallingConvention))
    (argumentLess : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps lessMemory (.variable ids.argument pointer) x)
    (argumentLessCast : model.cast x pointer pointer lessMemory = some x)
    (evalNeg : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps lessMemory (.variable ids.intNeg (unaryType pointer)) negValue)
    (findNeg : model.findFunction negValue = some negFundef)
    (negSignature : fundefType negFundef = .function [pointer] pointer
      Clight.defaultCallingConvention)
    (negSteps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling negFundef [x]
          (.call (some target) caller callerLocals callerTemps continuation) lessMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target negated)
          negMemory))
    (evalToNat : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps negMemory (.variable ids.toNat (unaryType pointer))
        toNatValue)
    (findToNat : model.findFunction toNatValue = some toNatFundef)
    (toNatSignature : fundefType toNatFundef = .function [pointer] pointer
      Clight.defaultCallingConvention)
    (negatedCast : model.cast negated pointer pointer negMemory = some negated)
    (toNatSteps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling toNatFundef [negated]
          (.call (some target) caller callerLocals callerTemps continuation) negMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          returnMemory))
    (returnCast : model.cast result pointer pointer returnMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) returnMemory finalMemory) :
    ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling (.internal (function pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) := by
  have body := function_body pointer ids
  simp only [statement, IntArithClight.returnCall, Clight.Statement.makeSeq,
    Clight.Statement.makeSeqFrom] at body
  have boxArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [ScalarClight.zero] [uint64Type]
        [zeroArgument] :=
    fun _ => .cons .constInt zeroCast .nil
  have lessArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals (temps.set ids.zeroTemporary zero) boxMemory
        [.variable ids.argument pointer, .tempVariable ids.zeroTemporary pointer]
        [pointer, pointer] [x, zero] :=
    fun _ => .cons (argument _) argumentCast
      (.cons CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self zeroPointerCast .nil)
  have negArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps lessMemory [.variable ids.argument pointer] [pointer]
        [x] :=
    fun _ => .cons (argumentLess _) argumentLessCast .nil
  have toNatArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals (temps.set ids.negTemporary negated) negMemory
        [.tempVariable ids.negTemporary pointer] [pointer] [negated] :=
    fun _ => .cons CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self negatedCast .nil
  intro caller target callerLocals callerTemps continuation
  have boxRun := fun f t l c k => Classical.choose_spec (boxSteps f t l c k)
  have lessRun := fun f t l c k => Classical.choose_spec (lessSteps f t l c k)
  have negRun := fun f t l c k => Classical.choose_spec (negSteps f t l c k)
  have toNatRun := fun f t l c k => Classical.choose_spec (toNatSteps f t l c k)
  apply Exists.intro
  clight_steps [entry, body, classifyBox, evalBox, findBox, boxSignature, boxArguments, boxRun,
    classifyLess, evalLess, findLess, lessSignature, lessArguments, lessRun, negative,
    classifyUnary, evalNeg, findNeg, negSignature, negArguments, negRun, evalToNat, findToNat,
    toNatSignature, toNatArguments, toNatRun, returnCast, freeLocals]

/--
The nonnegative branch of the Clight1 `lean_nat_abs` in any Clight model, for every function
found at each callee: `lean_box(0)` returns `zero`, leaving `boxMemory`, `lean_int_lt(x, zero)`
returns `less`, leaving `lessMemory`, and `less` is false; `lean_inc(x)` leaves `incMemory`, and
`lean_int_to_nat(x)` returns `result`, leaving `returnMemory`. Then the function returns `result`
and frees its locals. Each callee's run is a premise (`boxSteps`, `lessSteps`, `incSteps`,
`toNatSteps`) from its call state to the caller's `skip`, for every caller frame.
-/
theorem clight1_natAbs_nonnegative_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer : Clight.CType} {ids : Identifiers}
    {boxFundef lessFundef incFundef toNatFundef : Clight.Fundef}
    {x zeroArgument zero less result boxValue lessValue incValue toNatValue : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory boxMemory lessMemory incMemory returnMemory finalMemory :
      model.Memory}
    (entry : functionEntry (function pointer ids) [x] initialMemory locals temps bodyMemory)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps boxMemory (.variable ids.argument pointer) x)
    (argumentCast : model.cast x pointer pointer boxMemory = some x)
    (classifyBox :
      model.classifyFunction (NatToIntClight.bigType pointer) =
        some ([uint64Type], pointer, Clight.defaultCallingConvention))
    (evalBox : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.box (NatToIntClight.bigType pointer)) boxValue)
    (findBox : model.findFunction boxValue = some boxFundef)
    (boxSignature : fundefType boxFundef = .function [uint64Type] pointer
      Clight.defaultCallingConvention)
    (zeroCast :
      model.cast (model.intValue (UInt32.ofNat 0)) signedIntType uint64Type bodyMemory =
        some zeroArgument)
    (boxSteps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling boxFundef [zeroArgument]
          (.call (some target) caller callerLocals callerTemps continuation) bodyMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target zero)
          boxMemory))
    (classifyLess :
      model.classifyFunction (NatCompareClight.binaryType pointer boolType) =
        some ([pointer, pointer], boolType, Clight.defaultCallingConvention))
    (evalLess : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps boxMemory
        (.variable ids.intLt (NatCompareClight.binaryType pointer boolType)) lessValue)
    (findLess : model.findFunction lessValue = some lessFundef)
    (lessSignature : fundefType lessFundef = .function [pointer, pointer] boolType
      Clight.defaultCallingConvention)
    (zeroPointerCast : model.cast zero pointer pointer boxMemory = some zero)
    (lessSteps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling lessFundef [x, zero]
          (.call (some target) caller callerLocals callerTemps continuation) boxMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target less)
          lessMemory))
    (nonnegative : model.boolValue less boolType lessMemory = some false)
    (classifyInc :
      model.classifyFunction (decType pointer) =
        some ([pointer], .void, Clight.defaultCallingConvention))
    (argumentLess : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps lessMemory (.variable ids.argument pointer) x)
    (argumentLessCast : model.cast x pointer pointer lessMemory = some x)
    (evalInc : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps lessMemory (.variable ids.inc (decType pointer)) incValue)
    (findInc : model.findFunction incValue = some incFundef)
    (incSignature : fundefType incFundef = .function [pointer] .void
      Clight.defaultCallingConvention)
    (incSteps : ∀ (caller : Clight.Function) (callerLocals : LocalEnvironment model)
      (callerTemps : TempEnvironment model) (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling incFundef [x]
          (.call none caller callerLocals callerTemps continuation) lessMemory)
        traces
        (.executing caller .skip continuation callerLocals callerTemps incMemory))
    (classifyUnary :
      model.classifyFunction (unaryType pointer) =
        some ([pointer], pointer, Clight.defaultCallingConvention))
    (argumentInc : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps incMemory (.variable ids.argument pointer) x)
    (argumentIncCast : model.cast x pointer pointer incMemory = some x)
    (evalToNat : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps incMemory (.variable ids.toNat (unaryType pointer))
        toNatValue)
    (findToNat : model.findFunction toNatValue = some toNatFundef)
    (toNatSignature : fundefType toNatFundef = .function [pointer] pointer
      Clight.defaultCallingConvention)
    (toNatSteps : ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling toNatFundef [x]
          (.call (some target) caller callerLocals callerTemps continuation) incMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          returnMemory))
    (returnCast : model.cast result pointer pointer returnMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) returnMemory finalMemory) :
    ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      ∃ traces, Steps model functionEntry
        (.calling (.internal (function pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) := by
  have body := function_body pointer ids
  simp only [statement, IntArithClight.returnCall, Clight.Statement.makeSeq,
    Clight.Statement.makeSeqFrom] at body
  have boxArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [ScalarClight.zero] [uint64Type]
        [zeroArgument] :=
    fun _ => .cons .constInt zeroCast .nil
  have lessArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals (temps.set ids.zeroTemporary zero) boxMemory
        [.variable ids.argument pointer, .tempVariable ids.zeroTemporary pointer]
        [pointer, pointer] [x, zero] :=
    fun _ => .cons (argument _) argumentCast
      (.cons CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self zeroPointerCast .nil)
  have incArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps lessMemory [.variable ids.argument pointer] [pointer]
        [x] :=
    fun _ => .cons (argumentLess _) argumentLessCast .nil
  have toNatArguments : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps incMemory [.variable ids.argument pointer] [pointer]
        [x] :=
    fun _ => .cons (argumentInc _) argumentIncCast .nil
  intro caller target callerLocals callerTemps continuation
  have boxRun := fun f t l c k => Classical.choose_spec (boxSteps f t l c k)
  have lessRun := fun f t l c k => Classical.choose_spec (lessSteps f t l c k)
  have incRun := fun f l c k => Classical.choose_spec (incSteps f l c k)
  have toNatRun := fun f t l c k => Classical.choose_spec (toNatSteps f t l c k)
  apply Exists.intro
  clight_steps [entry, body, classifyBox, evalBox, findBox, boxSignature, boxArguments, boxRun,
    classifyLess, evalLess, findLess, lessSignature, lessArguments, lessRun, nonnegative,
    classifyInc, evalInc, findInc, incSignature, incArguments, incRun, classifyUnary, evalToNat,
    findToNat, toNatSignature, toNatArguments, toNatRun, returnCast, freeLocals]

end Steps

end CertiLean.EmitC.NatAbsClight
