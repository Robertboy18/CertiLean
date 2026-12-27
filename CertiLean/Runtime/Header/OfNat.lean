/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.NatCompare

/-!
# The executions of the scalar branch of `lean_uintN_of_nat`

The executions of the CompCert 3.18 Clight1 body `clight1OfNatFunction kind` of
`Runtime.Header.Inline.OfNatDefinitions`: `lean_uint8_of_nat`, `lean_uint16_of_nat`,
`lean_uint32_of_nat`, `lean_uint64_of_nat` and `lean_usize_of_nat` (lean.h:2252, :2290, :2327,
:2365, :2443), the Lean 4.37.0 runtime-header functions behind the externs `UInt8.ofNat`, …,
`USize.ofNat`, at every kind `kind`.

* `scalarValue_eval`: the value of the scalar branch, `(uintN_t)(lean_unbox(a))` converted to
  the type of the conditional, from the casts of the read of `_t'3`.
* `clight1_ofNat_scalar_steps`: in any Clight model, from the call state on the argument `x` to
  the caller's `skip`, with traces that do not depend on the caller frame: `lean_is_scalar(x)`
  answers true, the external found at `lean_unbox` returns `unboxed` on `[x]` without an event
  or a memory change, the scalar branch converts it to `converted`, and the function returns the
  cast `result` of `converted` to `uintN_t`.

* `clight1_intOfNat_scalar_steps`: the same for the Clight1 body `clight1IntOfNatFunction kind`
  of `lean_int8_of_nat`, …, `lean_isize_of_nat` (lean.h:2512, :2653, :2793, :2933, :3075), the
  functions behind the externs `Int8.ofNat`, …, `ISize.ofNat`: the scalar branch casts the result
  `unboxed` of `lean_unbox` to `intN_t` and stores the cast to the type of `res` in the block of
  the variable `res`, and the function returns the cast `result` of the read of `res`, converted
  to `uintN_t`.

The big branches, which call the external `lean_uintN_of_big_nat` or `lean_intN_of_big_int` on a
`Nat` that is not a scalar, are not executed by these theorems: the source model has no step of
the externs on such a number (`Source.Model.Prim.uintOfNat` takes `n < smallNatBound lean64`).
-/

@[expose] public section

namespace CertiLean.EmitC.OfNatClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The identifiers `1` to `8`, then `19` and `20`, in the order of the fields. -/
def sliceIdentifiers : Identifiers where
  isScalar := .one
  unbox := .bit0 .one
  big := .bit1 .one
  argument := .bit0 (.bit0 .one)
  isScalarTemporary := .bit1 (.bit0 .one)
  resultTemporary := .bit0 (.bit1 .one)
  unboxTemporary := .bit1 (.bit1 .one)
  bigTemporary := .bit0 (.bit0 (.bit0 .one))
  intBig := .bit1 (.bit1 (.bit0 (.bit0 .one)))
  intResult := .bit0 (.bit0 (.bit1 (.bit0 .one)))

/-- The body of the Clight1 `lean_uintN_of_nat` reads its parameter from memory. -/
theorem clight1OfNatFunction_body (kind : Kind) (pointer : Clight.CType) (ids : Identifiers) :
    (clight1OfNatFunction kind pointer ids).body =
      ofNatStatement kind pointer ids (.variable ids.argument pointer) :=
  rfl

/-- The body of the Clight1 `lean_intN_of_nat` reads its parameter from memory; so does that of
`lean_intN_of_int`, at the inner call `ofIntInner`. -/
theorem clight1IntOfNatFunction_body (kind : Kind) (pointer : Clight.CType)
    (ids : Identifiers) (inner : Inner := unboxInner ids) :
    (clight1IntOfNatFunction kind pointer ids inner).body =
      intOfNatStatement kind pointer ids (.variable ids.argument pointer) inner :=
  rfl

section Steps

open ClightSemantics

/-- The casts of the scalar branch of `kind` on the result `unboxed` of `lean_unbox` at `memory`:
to the type `narrow` of `kind.narrow` and then to the type of the conditional, or directly to the
type of the conditional for `lean_usize_of_nat`, with the value `converted`. -/
def ScalarCasts (model : Model) (kind : Kind) (memory : model.Memory)
    (unboxed converted : model.Value) : Prop :=
  match kind.narrow with
  | some narrow => ∃ narrowed : model.Value,
      model.cast unboxed uint64Type narrow memory = some narrowed ∧
        model.cast narrowed narrow kind.width.operationType memory = some converted
  | none => model.cast unboxed uint64Type kind.width.operationType memory = some converted

/-- The value of the scalar branch of `kind`, over the read of the temporary `temporary` just set
to `unboxed`, is `converted` when its casts give `converted` (`ScalarCasts`). -/
theorem scalarValue_eval {model : Model} {locals : LocalEnvironment model}
    {temps : TempEnvironment model} {memory : model.Memory} {kind : Kind}
    {temporary : Clight.Ident} {unboxed converted : model.Value}
    (casts : ScalarCasts model kind memory unboxed converted) :
    EvalExpr model locals (temps.set temporary unboxed) memory
      (scalarValue kind (.tempVariable temporary uint64Type)) converted := by
  unfold ScalarCasts at casts
  unfold scalarValue
  split at casts
  · rename_i narrow named
    rw [named]
    obtain ⟨narrowed, first, second⟩ := casts
    exact .cast (.cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self first) second
  · rename_i named
    rw [named]
    exact .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self casts

/-- The unsigned scalar branch with either implementation of `lean_unbox`. The casts
and the release of locals take place in the memory returned by that call. -/
theorem clight1_ofNat_steps_of_unboxSteps {model : Model} {functionEntry : FunctionEntry model}
    {kind : Kind} {pointer : Clight.CType} {ids : Identifiers}
    {unbox : Clight.Fundef} {unboxTraces : List model.Trace} {unboxMemory : model.Memory}
    {x answer isScalarValue unboxValue unboxed converted result : model.Value}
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
    (scalar : model.boolValue answer uint8Type bodyMemory = some true)
    (classifyUnbox :
      model.classifyFunction (NatCompareClight.unboxType pointer) =
        some ([pointer], uint64Type, Clight.defaultCallingConvention))
    (evalUnbox : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) unboxValue)
    (findUnbox : model.findFunction unboxValue = some unbox)
    (unboxType : fundefType unbox = NatCompareClight.unboxType pointer)
    (unboxSteps : ∀ (function : Clight.Function) (target : Clight.Ident)
      (locals : LocalEnvironment model) (temps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling unbox [x] (.call (some target) function locals temps continuation) bodyMemory)
        unboxTraces
        (.executing function .skip continuation locals (temps.set target unboxed) unboxMemory))
    (casts : ScalarCasts model kind unboxMemory unboxed converted)
    (returnCast :
      model.cast converted kind.width.operationType kind.width.type unboxMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) unboxMemory finalMemory) :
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
  have convertEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.unboxTemporary unboxed) unboxMemory
        (scalarValue kind (.tempVariable ids.unboxTemporary uint64Type)) converted :=
    fun _ => scalarValue_eval casts
  have resultEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.resultTemporary converted) unboxMemory
        (.tempVariable ids.resultTemporary kind.width.operationType) converted :=
    fun _ => CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, callArgument,
    isScalarSteps, scalar, classifyUnbox, evalUnbox, findUnbox, unboxType, unboxSteps, convertEval,
    resultEval, returnCast, freeLocals]

/--
The scalar branch of the Clight1 `lean_uintN_of_nat` of `kind` in any Clight model:
`lean_is_scalar` answers a true `uint8_t` on `x`; the external `unboxExternal` found at
`lean_unbox` returns `unboxed` on `[x]` without an event or a memory change; the casts of the
scalar branch give `converted` (`ScalarCasts`), and its cast to `uintN_t` is `result`. Then the
function returns `result` and frees its locals.
-/
theorem clight1_ofNat_scalar_steps {model : Model} {functionEntry : FunctionEntry model}
    {kind : Kind} {pointer : Clight.CType} {ids : Identifiers}
    {unboxExternal : Clight.ExternalFunction}
    {x answer isScalarValue unboxValue unboxed converted result : model.Value}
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
    (scalar : model.boolValue answer uint8Type bodyMemory = some true)
    (classifyUnbox :
      model.classifyFunction (NatCompareClight.unboxType pointer) =
        some ([pointer], uint64Type, Clight.defaultCallingConvention))
    (evalUnbox : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.unbox (NatCompareClight.unboxType pointer)) unboxValue)
    (findUnbox :
      model.findFunction unboxValue =
        some (.external unboxExternal [pointer] uint64Type Clight.defaultCallingConvention))
    (unboxCall :
      model.externalCall unboxExternal [x] bodyMemory model.emptyTrace unboxed bodyMemory)
    (casts : ScalarCasts model kind bodyMemory unboxed converted)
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
  exact clight1_ofNat_steps_of_unboxSteps entry argument argumentCast classifyIsScalar
    evalIsScalar findIsScalar isScalarCall scalar classifyUnbox evalUnbox findUnbox rfl
    (fun _ _ _ _ _ => .cons (.externalFunction unboxCall) (.cons .returnState (.refl _)))
    casts returnCast freeLocals

/-- The value `narrowed` that the scalar branch of `lean_intN_of_nat` or `lean_intN_of_int` at the
inner call `inner` computes from the inner result `unboxed` at `memory`: the cast of `unboxed`
from `inner.result` to `intN_t` when `inner.cast`, `unboxed` itself otherwise. -/
def InnerCast (model : Model) (kind : Kind) (inner : Inner) (memory : model.Memory)
    (unboxed narrowed : model.Value) : Prop :=
  cond inner.cast (model.cast unboxed inner.result kind.signedType memory = some narrowed)
    (narrowed = unboxed)

/--
The scalar branch of the Clight1 `lean_intN_of_nat` or `lean_intN_of_int` of `kind` at the inner
call `inner` in any Clight model: `lean_is_scalar` answers a true `uint8_t` on `x`; the function
value of `inner.function` finds `innerFunction`, of the type `inner.type pointer`, whose call on
`[x]` returns `unboxed` to the temporary `_t'3` in `innerMemory` (`innerCall`); the scalar branch
computes `narrowed` from it (`InnerCast`), whose cast to the type of `res` is `stored`; the
variable `res` lives at `block`, storing `stored` there leaves `storedMemory`, and `res` then
reads `loaded`; the cast of `loaded` to `uintN_t` is `converted`, and its cast to the return type
is `result`. Then the function returns `result` and frees its locals.
-/
theorem clight1_intOfNat_inner_steps {model : Model} {functionEntry : FunctionEntry model}
    {kind : Kind} {pointer : Clight.CType} {ids : Identifiers} {inner : Inner}
    {innerFunction : Clight.Fundef}
    {x answer isScalarValue innerValue unboxed narrowed stored loaded converted
      result : model.Value}
    {innerTraces : List model.Trace} {block : model.Block}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory innerMemory storedMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1IntOfNatFunction kind pointer ids inner) [x] initialMemory locals
        temps bodyMemory)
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
    (classifyInner :
      model.classifyFunction (inner.type pointer) =
        some ([pointer], inner.result, Clight.defaultCallingConvention))
    (evalInner : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable inner.function (inner.type pointer))
        innerValue)
    (findInner : model.findFunction innerValue = some innerFunction)
    (innerType : fundefType innerFunction = inner.type pointer)
    (innerCall : ∀ (temps : TempEnvironment model) (continuation : Continuation model),
      Steps model functionEntry
        (.calling innerFunction [x]
          (.call (some ids.unboxTemporary) (clight1IntOfNatFunction kind pointer ids inner)
            locals temps continuation) bodyMemory)
        innerTraces
        (.executing (clight1IntOfNatFunction kind pointer ids inner) .skip continuation locals
          (temps.set ids.unboxTemporary unboxed) innerMemory))
    (resultBlock : locals ids.intResult = some (block, kind.signedType))
    (narrowCast : InnerCast model kind inner innerMemory unboxed narrowed)
    (storeCast :
      model.cast narrowed (cond inner.cast kind.signedType inner.result) kind.signedType
        innerMemory = some stored)
    (store :
      model.assign kind.signedType innerMemory block model.zeroOffset model.fullBitfield stored
        storedMemory)
    (resultRead : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory
        (.variable ids.intResult kind.signedType) loaded)
    (unsignedCast :
      model.cast loaded kind.signedType kind.width.type storedMemory = some converted)
    (returnCast : model.cast converted kind.width.type kind.width.type storedMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) storedMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (clight1IntOfNatFunction kind pointer ids inner)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) := by
  obtain ⟨function, resultType, cast⟩ := inner
  have body := clight1IntOfNatFunction_body kind pointer ids ⟨function, resultType, cast⟩
  rw [intOfNatStatement] at body
  have callArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.argument pointer] [pointer]
        [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have isScalarSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) isScalarCall function
    ids.isScalarTemporary
  have resultLocation : ∀ temps : TempEnvironment model,
      EvalLValue model locals temps innerMemory (.variable ids.intResult kind.signedType)
        block model.zeroOffset model.fullBitfield :=
    fun _ => .local resultBlock
  have returnEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory
        (.cast (.variable ids.intResult kind.signedType) kind.width.type) converted :=
    fun _ => .cast (resultRead _) unsignedCast
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  cases cast
  · simp only [InnerCast, Bool.cond_false] at narrowCast storeCast
    subst narrowCast
    simp only [Inner.value, Bool.cond_false] at body
    have narrowEval : ∀ temps : TempEnvironment model,
        EvalExpr model locals (temps.set ids.unboxTemporary narrowed) innerMemory
          (.tempVariable ids.unboxTemporary resultType) narrowed :=
      fun _ => CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self
    clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, callArgument,
      isScalarSteps, scalar, classifyInner, evalInner, findInner, innerType, innerCall,
      resultLocation, narrowEval, storeCast, store, returnEval, returnCast, freeLocals]
  · simp only [InnerCast, Bool.cond_true] at narrowCast storeCast
    simp only [Inner.value, Bool.cond_true] at body
    have narrowEval : ∀ temps : TempEnvironment model,
        EvalExpr model locals (temps.set ids.unboxTemporary unboxed) innerMemory
          (.cast (.tempVariable ids.unboxTemporary resultType) kind.signedType) narrowed :=
      fun _ => .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self narrowCast
    clight_steps [entry, body, classifyIsScalar, evalIsScalar, findIsScalar, callArgument,
      isScalarSteps, scalar, classifyInner, evalInner, findInner, innerType, innerCall,
      resultLocation, narrowEval, storeCast, store, returnEval, returnCast, freeLocals]

/--
The scalar branch of the Clight1 `lean_intN_of_nat` of `kind` in any Clight model:
`lean_is_scalar` answers a true `uint8_t` on `x`; the external `unboxExternal` found at
`lean_unbox` returns `unboxed` on `[x]` without an event or a memory change; its cast to `intN_t`
is `narrowed`, whose cast to the type of `res` is `stored`; the variable `res` lives at `block`,
storing `stored` there leaves `storedMemory`, and `res` then reads `loaded`; the cast of `loaded`
to `uintN_t` is `converted`, and its cast to the return type is `result`. Then the function
returns `result` and frees its locals. (`clight1_intOfNat_inner_steps` at the inner call
`unboxInner ids`.)
-/
theorem clight1_intOfNat_scalar_steps {model : Model} {functionEntry : FunctionEntry model}
    {kind : Kind} {pointer : Clight.CType} {ids : Identifiers}
    {unboxExternal : Clight.ExternalFunction}
    {x answer isScalarValue unboxValue unboxed narrowed stored loaded converted
      result : model.Value}
    {block : model.Block}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory storedMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1IntOfNatFunction kind pointer ids) [x] initialMemory locals temps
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
    (findUnbox :
      model.findFunction unboxValue =
        some (.external unboxExternal [pointer] uint64Type Clight.defaultCallingConvention))
    (unboxCall :
      model.externalCall unboxExternal [x] bodyMemory model.emptyTrace unboxed bodyMemory)
    (resultBlock : locals ids.intResult = some (block, kind.signedType))
    (narrowCast : model.cast unboxed uint64Type kind.signedType bodyMemory = some narrowed)
    (storeCast : model.cast narrowed kind.signedType kind.signedType bodyMemory = some stored)
    (store :
      model.assign kind.signedType bodyMemory block model.zeroOffset model.fullBitfield stored
        storedMemory)
    (resultRead : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps storedMemory
        (.variable ids.intResult kind.signedType) loaded)
    (unsignedCast :
      model.cast loaded kind.signedType kind.width.type storedMemory = some converted)
    (returnCast : model.cast converted kind.width.type kind.width.type storedMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) storedMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal (clight1IntOfNatFunction kind pointer ids)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target result)
          finalMemory) :=
  clight1_intOfNat_inner_steps (innerFunction := .external unboxExternal [pointer] uint64Type
      Clight.defaultCallingConvention) entry argument argumentCast classifyIsScalar evalIsScalar
    findIsScalar isScalarCall scalar classifyUnbox evalUnbox findUnbox rfl
    (fun _ _ => .cons (.externalFunction unboxCall) (.cons .returnState (.refl _))) resultBlock
    narrowCast storeCast store resultRead unsignedCast returnCast freeLocals

end Steps

end CertiLean.EmitC.OfNatClight
