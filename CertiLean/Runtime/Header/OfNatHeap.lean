/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import CertiLean.Runtime.Header.OfNat

/-!
# Heap branch of the unsigned conversions

The header tests the argument, calls the big-number helper, casts its result
to the conditional expression's type and then to the unsigned return type.
-/

@[expose] public section

namespace CertiLean.EmitC.OfNatClight

open CertiLean.CompCert.V318
open CertiLean.EmitC
open ClightSemantics

/-- A false scalar test and a pure external conversion give a run of
`lean_uintN_of_nat` for every width and caller frame. -/
theorem clight1_ofNat_big_steps {model : Model} {functionEntry : FunctionEntry model}
    {kind : Kind} {pointer : Clight.CType} {ids : Identifiers}
    {bigExternal : Clight.ExternalFunction}
    {x answer isScalarValue bigValue bigResult converted result : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1OfNatFunction kind pointer ids) [x] initialMemory locals temps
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
    (classifyBig :
      model.classifyFunction (bigType kind pointer) =
        some ([pointer], kind.width.type, Clight.defaultCallingConvention))
    (evalBig : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.big (bigType kind pointer)) bigValue)
    (findBig :
      model.findFunction bigValue =
        some (.external bigExternal [pointer] kind.width.type Clight.defaultCallingConvention))
    (bigCall :
      model.externalCall bigExternal [x] bodyMemory model.emptyTrace bigResult bodyMemory)
    (cast : model.cast bigResult kind.width.type kind.width.operationType bodyMemory = some converted)
    (returnCast :
      model.cast converted kind.width.operationType kind.width.type bodyMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) bodyMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (clight1OfNatFunction kind pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) := by
  have body := clight1OfNatFunction_body kind pointer ids
  rw [ofNatStatement] at body
  have callArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.argument pointer] [pointer]
        [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have isScalarSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) isScalarCall function
    ids.isScalarTemporary
  have bigSteps : ∀ (function : Clight.Function) (target : Clight.Ident)
      (locals : LocalEnvironment model) (temps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.external bigExternal [pointer] kind.width.type
            Clight.defaultCallingConvention) [x]
          (.call (some target) function locals temps continuation) bodyMemory)
        [model.emptyTrace, model.emptyTrace]
        (.executing function .skip continuation locals (temps.set target bigResult)
          bodyMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction bigCall) (.cons .returnState (.refl _))
  have convertEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.bigTemporary bigResult) bodyMemory
        (.cast (.tempVariable ids.bigTemporary kind.width.type) kind.width.operationType) converted :=
    fun _ => .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self cast
  have resultEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.resultTemporary converted) bodyMemory
        (.tempVariable ids.resultTemporary kind.width.operationType) converted :=
    fun _ => CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, callArgument,
    isScalarSteps, heap, classifyBig, evalBig, findBig, bigSteps, convertEval,
    resultEval, returnCast, freeLocals]

end CertiLean.EmitC.OfNatClight
