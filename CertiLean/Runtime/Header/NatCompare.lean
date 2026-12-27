/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Runtime.Header.Clight1

/-!
# The executions of the `Nat` comparisons

The executions of the CompCert 3.18 Clight bodies of `Runtime.Header.Inline.Nat.CompareDefinitions`:
`lean_nat_eq`, `lean_nat_lt` and `lean_nat_le` (`compareFunction`) and their `dec` wrappers
`lean_nat_dec_eq`, `lean_nat_dec_lt` and `lean_nat_dec_le` (`decFunction`), the Lean 4.37.0
runtime-header functions behind the externs `Nat.decEq`, `Nat.decLt` and `Nat.decLe`
(lean.h:1807-1851).

These are the six bodies as `clightgen` prints them (after and before `SimplLocals`), at the
identifiers `sliceIdentifiers`. `clight1CompareFunction` and `clight1DecFunction` are the forms
before `SimplLocals`, whose bodies read both parameters from memory
(`clight1CompareFunction_body`, `clight1DecFunction_body`).

In any Clight model, from the call state to the caller's `skip`:

* `clight1_compare_scalar_steps`: both `lean_is_scalar` calls answer true and the function
  returns the cast of `a1 op a2`;
* `clight1_compare_heap_steps`: the first call answers false, or the first answers true and
  the second false, and the function returns the cast of the slow-path result;
* `clight1_dec_steps`: the wrapper returns the cast of the comparison's result.

The facts of the body that do not depend on the branch are `Environment`; those of each
branch are `ScalarBranch` and `HeapBranch`.
-/

@[expose] public section

namespace CertiLean.EmitC.NatCompareClight

open CertiLean.CompCert.V318
open CertiLean.EmitC

/-- The identifiers `1` to `13`, in the order of the fields. -/
def sliceIdentifiers : Identifiers where
  isScalar := .one
  big := .bit0 .one
  compare := .bit1 .one
  first := .bit0 (.bit0 .one)
  second := .bit1 (.bit0 .one)
  callTemporary := .bit0 (.bit1 .one)
  firstScalarTemporary := .bit1 (.bit1 .one)
  bothTemporary := .bit0 (.bit0 (.bit0 .one))
  secondScalarTemporary := .bit1 (.bit0 (.bit0 .one))
  scalarToInt := .bit0 (.bit1 (.bit0 .one))
  unbox := .bit1 (.bit1 (.bit0 .one))
  firstIntTemporary := .bit0 (.bit0 (.bit1 .one))
  secondIntTemporary := .bit1 (.bit0 (.bit1 .one))

/-- Before `SimplLocals`, the comparison reads both parameters from memory. -/
theorem clight1CompareFunction_body (fastPath : FastPath) (operation : Clight.BinaryOperation)
    (pointer : Clight.CType) (ids : Identifiers) :
    (clight1CompareFunction fastPath operation pointer ids).body =
      compareStatement fastPath operation pointer ids
        (.variable ids.first pointer) (.variable ids.second pointer) :=
  rfl

/-- Before `SimplLocals`, the wrapper reads both parameters from memory. -/
theorem clight1DecFunction_body (pointer : Clight.CType) (ids : Identifiers) :
    (clight1DecFunction pointer ids).body =
      decStatement pointer ids (.variable ids.first pointer) (.variable ids.second pointer) :=
  rfl

/-! ## Executions in a Clight model -/

section Steps

open ClightSemantics

/-- The parameter reads of a body in the local environment `locals` and memory `memory`: they
give `x` and `y` at every temporary environment, and both values are unchanged by the cast to
`pointer`. -/
structure Arguments (model : Model) (locals : LocalEnvironment model) (memory : model.Memory)
    (pointer : Clight.CType) (ids : Identifiers) (x y : model.Value) : Prop where
  first : ∀ temps : TempEnvironment model,
    EvalExpr model locals temps memory (.variable ids.first pointer) x
  second : ∀ temps : TempEnvironment model,
    EvalExpr model locals temps memory (.variable ids.second pointer) y
  firstCast : model.cast x pointer pointer memory = some x
  secondCast : model.cast y pointer pointer memory = some y

/-- At every temporary environment, the two parameters, each cast to `pointer`, evaluate as an
argument list to `[x, y]`. -/
theorem Arguments.list {model : Model} {locals : LocalEnvironment model} {memory : model.Memory}
    {pointer : Clight.CType} {ids : Identifiers} {x y : model.Value}
    (arguments : Arguments model locals memory pointer ids x y)
    (temps : TempEnvironment model) :
    EvalExprList model locals temps memory
      [.variable ids.first pointer, .variable ids.second pointer] [pointer, pointer] [x, y] :=
  .cons (arguments.first temps) arguments.firstCast
    (.cons (arguments.second temps) arguments.secondCast .nil)

/--
The facts of a comparison body that do not depend on its branch, in the local environment
`locals` and memory `memory` of its execution: the parameter reads (`Arguments`), the
classification of the function types `uint8_t (lean_object *)` and
`bool (lean_object *, lean_object *)`, and function values of the names `lean_is_scalar` and
`lean_nat_big_*` that find `AdaptedHeader.isScalarFundef pointer` and `bigFundef pointer big`.
-/
structure Environment (model : Model) (locals : LocalEnvironment model) (memory : model.Memory)
    (pointer : Clight.CType) (ids : Identifiers) (big : Clight.ExternalFunction)
    (x y : model.Value) : Prop extends Arguments model locals memory pointer ids x y where
  classifyIsScalar :
    model.classifyFunction (isScalarType pointer) =
      some ([pointer], uint8Type, Clight.defaultCallingConvention)
  classifyBig :
    model.classifyFunction (binaryType pointer boolType) =
      some ([pointer, pointer], boolType, Clight.defaultCallingConvention)
  isScalarFunction :
    ∃ value : model.Value,
      (∀ temps : TempEnvironment model,
        EvalExpr model locals temps memory (.variable ids.isScalar (isScalarType pointer))
          value) ∧
      model.findFunction value = some (AdaptedHeader.isScalarFundef pointer)
  bigFunction :
    ∃ value : model.Value,
      (∀ temps : TempEnvironment model,
        EvalExpr model locals temps memory (.variable ids.big (binaryType pointer boolType))
          value) ∧
      model.findFunction value = some (bigFundef pointer big)

/-- `lean_is_scalar` on `value` answers `answer` without an event or a memory change. -/
def IsScalarAnswer (model : Model) (memory : model.Memory) (value answer : model.Value) :
    Prop :=
  model.externalCall AdaptedHeader.isScalar [value] memory model.emptyTrace answer memory

/--
The scalar branch on `x` and `y` at `memory`: `lean_is_scalar` answers a true `uint8_t` on `x`
and on `y`, the `&&` casts the second answer to a `bool` that is true at `int`, and
`x operation y` is a value whose cast from `int` to `bool` is `result`.
-/
structure ScalarBranch (model : Model) (memory : model.Memory)
    (operation : Clight.BinaryOperation) (pointer : Clight.CType) (x y result : model.Value) :
    Prop where
  first : ∃ answer, IsScalarAnswer model memory x answer ∧
    model.boolValue answer uint8Type memory = some true
  second : ∃ answer both, IsScalarAnswer model memory y answer ∧
    model.cast answer uint8Type boolType memory = some both ∧
    model.boolValue both signedIntType memory = some true
  compare : ∃ value, model.binary operation x pointer y pointer memory = some value ∧
    model.cast value signedIntType boolType memory = some result

/--
The heap branch on `x` and `y` at `memory`: the `&&` is false, either because `lean_is_scalar`
answers a false `uint8_t` on `x` (and the `int` zero is false) or because it answers true on
`x` and false on `y` (cast to `bool`, then read at `int`); the external `big` on `[x, y]`
returns, without an event or a memory change, a value whose cast to `bool` is `result`.
-/
structure HeapBranch (model : Model) (memory : model.Memory) (big : Clight.ExternalFunction)
    (x y result : model.Value) : Prop where
  condition :
    (∃ answer, IsScalarAnswer model memory x answer ∧
        model.boolValue answer uint8Type memory = some false ∧
        model.boolValue (model.intValue (UInt32.ofNat 0)) signedIntType memory = some false) ∨
      (∃ answer, IsScalarAnswer model memory x answer ∧
        model.boolValue answer uint8Type memory = some true ∧
        ∃ secondAnswer both, IsScalarAnswer model memory y secondAnswer ∧
          model.cast secondAnswer uint8Type boolType memory = some both ∧
          model.boolValue both signedIntType memory = some false)
  call : ∃ value, model.externalCall big [x, y] memory model.emptyTrace value memory ∧
    model.cast value boolType boolType memory = some result

/--
The scalar branch of the Clight1 `lean_nat_eq`, `lean_nat_lt` or `lean_nat_le` in any Clight
model: both `lean_is_scalar` calls answer true, and the function returns the cast of
`x operation y` to `bool` and frees its parameters.
-/
theorem clight1_compare_scalar_steps {model : Model} {functionEntry : FunctionEntry model}
    {operation : Clight.BinaryOperation} {pointer : Clight.CType} {ids : Identifiers}
    {big : Clight.ExternalFunction} {x y result : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1CompareFunction .word operation pointer ids) [x, y] initialMemory
        locals temps bodyMemory)
    (environment : Environment model locals bodyMemory pointer ids big x y)
    (branch : ScalarBranch model bodyMemory operation pointer x y result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) bodyMemory finalMemory)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
    (continuation : Continuation model) :
    ∃ traces,
      Steps model functionEntry
        (.calling (.internal (clight1CompareFunction .word operation pointer ids)) [x, y]
          (.call (some temporary) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set temporary result)
          finalMemory) := by
  have body := clight1CompareFunction_body .word operation pointer ids
  obtain ⟨isScalarValue, evalIsScalar, findIsScalar⟩ := environment.isScalarFunction
  obtain ⟨firstAnswer, firstCall, firstTrue⟩ := branch.first
  obtain ⟨secondAnswer, both, secondCall, bothCast, bothTrue⟩ := branch.second
  obtain ⟨compareValue, compare, returnCast⟩ := branch.compare
  have firstArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.first pointer] [pointer] [x] :=
    fun temps => .cons (environment.first temps) environment.firstCast .nil
  have secondArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.second pointer] [pointer] [y] :=
    fun temps => .cons (environment.second temps) environment.secondCast .nil
  have compareEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.binary operation (.variable ids.first pointer) (.variable ids.second pointer)
          signedIntType) compareValue :=
    fun temps => .binary (environment.first temps) (environment.second temps) compare
  have bothEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.secondScalarTemporary secondAnswer) bodyMemory
        (.cast (.tempVariable ids.secondScalarTemporary uint8Type) boolType) both :=
    fun _ => .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self bothCast
  have firstSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) firstCall function
    ids.firstScalarTemporary
  have secondSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) secondCall function
    ids.secondScalarTemporary
  rw [compareStatement, fastStatement] at body
  apply Exists.intro
  clight_steps [entry, body, environment.classifyIsScalar, evalIsScalar, findIsScalar,
    firstArgument, firstSteps, firstTrue, secondArgument, secondSteps, bothEval, bothTrue,
    compareEval, returnCast, freeLocals]

/--
The heap branch of the Clight1 `lean_nat_eq`, `lean_nat_lt` or `lean_nat_le` in any Clight
model: the `&&` of the two `lean_is_scalar` calls is false, and the function returns the
cast to `bool` of the result of the external `big` on `[x, y]` and frees its parameters.
-/
theorem clight1_compare_heap_steps {model : Model} {functionEntry : FunctionEntry model}
    {fastPath : FastPath} {operation : Clight.BinaryOperation} {pointer : Clight.CType}
    {ids : Identifiers}
    {big : Clight.ExternalFunction} {x y result : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1CompareFunction fastPath operation pointer ids) [x, y] initialMemory
        locals temps bodyMemory)
    (environment : Environment model locals bodyMemory pointer ids big x y)
    (branch : HeapBranch model bodyMemory big x y result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) bodyMemory finalMemory)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
    (continuation : Continuation model) :
    ∃ traces,
      Steps model functionEntry
        (.calling (.internal (clight1CompareFunction fastPath operation pointer ids)) [x, y]
          (.call (some temporary) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set temporary result)
          finalMemory) := by
  have body := clight1CompareFunction_body fastPath operation pointer ids
  rw [compareStatement] at body
  obtain ⟨isScalarValue, evalIsScalar, findIsScalar⟩ := environment.isScalarFunction
  obtain ⟨bigValue, evalBig, findBig⟩ := environment.bigFunction
  obtain ⟨bigResult, bigCall, returnCast⟩ := branch.call
  have firstArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.first pointer] [pointer] [x] :=
    fun temps => .cons (environment.first temps) environment.firstCast .nil
  have bothArguments := environment.list
  have bigSteps : ∀ (function : Clight.Function) (temporary : Clight.Ident)
      (locals : LocalEnvironment model) (temps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling (bigFundef pointer big) [x, y]
          (.call (some temporary) function locals temps continuation) bodyMemory)
        [model.emptyTrace, model.emptyTrace]
        (.executing function .skip continuation locals (temps.set temporary bigResult)
          bodyMemory) :=
    fun _ _ _ _ _ => .cons (.externalFunction bigCall) (.cons .returnState (.refl _))
  rcases branch.condition with
    ⟨firstAnswer, firstCall, firstFalse, zeroFalse⟩ |
      ⟨firstAnswer, firstCall, firstTrue, secondAnswer, both, secondCall, bothCast, bothFalse⟩
  · have firstSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
      (functionEntry := functionEntry) (objectPointerType := pointer) firstCall function
      ids.firstScalarTemporary
    have zeroEval : ∀ temps : TempEnvironment model,
        EvalExpr model locals temps bodyMemory ScalarClight.zero
          (model.intValue (UInt32.ofNat 0)) :=
      fun _ => .constInt
    apply Exists.intro
    clight_steps [entry, body, environment.classifyIsScalar, evalIsScalar, findIsScalar,
      firstArgument, firstSteps, firstFalse, zeroEval, zeroFalse, environment.classifyBig,
      evalBig, findBig, bothArguments, bigSteps, returnCast, freeLocals]
  · have secondArgument : ∀ temps : TempEnvironment model,
        EvalExprList model locals temps bodyMemory [.variable ids.second pointer] [pointer] [y] :=
      fun temps => .cons (environment.second temps) environment.secondCast .nil
    have bothEval : ∀ temps : TempEnvironment model,
        EvalExpr model locals (temps.set ids.secondScalarTemporary secondAnswer) bodyMemory
          (.cast (.tempVariable ids.secondScalarTemporary uint8Type) boolType) both :=
      fun _ => .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self bothCast
    have firstSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
      (functionEntry := functionEntry) (objectPointerType := pointer) firstCall function
      ids.firstScalarTemporary
    have secondSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
      (functionEntry := functionEntry) (objectPointerType := pointer) secondCall function
      ids.secondScalarTemporary
    apply Exists.intro
    clight_steps [entry, body, environment.classifyIsScalar, evalIsScalar, findIsScalar,
      firstArgument, firstSteps, firstTrue, secondArgument, secondSteps, bothEval, bothFalse,
      environment.classifyBig, evalBig, findBig, bothArguments, bigSteps, returnCast,
      freeLocals]

/--
The Clight1 `lean_nat_dec_eq`, `lean_nat_dec_lt` or `lean_nat_dec_le` in any Clight model:
the wrapper calls the comparison `compare` on its two parameters, which returns `answer` into
`_t'1` at `callMemory` (`call`, at every continuation), and returns the cast of `answer` from
`bool` to `uint8_t` and frees its parameters.
-/
theorem clight1_dec_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer : Clight.CType} {ids : Identifiers} {compare : Clight.Function}
    {x y answer result compareValue : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory callMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1DecFunction pointer ids) [x, y] initialMemory locals temps
        bodyMemory)
    (arguments : Arguments model locals bodyMemory pointer ids x y)
    (classifyCompare :
      model.classifyFunction (binaryType pointer boolType) =
        some ([pointer, pointer], boolType, Clight.defaultCallingConvention))
    (evalCompare :
      ∀ temps : TempEnvironment model,
        EvalExpr model locals temps bodyMemory
          (.variable ids.compare (binaryType pointer boolType)) compareValue)
    (findCompare : model.findFunction compareValue = some (.internal compare))
    (compareType :
      fundefType (.internal compare) =
        .function [pointer, pointer] boolType Clight.defaultCallingConvention)
    (call :
      ∀ continuation : Continuation model, ∃ traces,
        Steps model functionEntry
          (.calling (.internal compare) [x, y]
            (.call (some ids.callTemporary) (clight1DecFunction pointer ids) locals temps
              continuation) bodyMemory)
          traces
          (.executing (clight1DecFunction pointer ids) .skip continuation locals
            (temps.set ids.callTemporary answer) callMemory))
    (returnCast : model.cast answer boolType uint8Type callMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) callMemory finalMemory)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
    (continuation : Continuation model) :
    ∃ traces,
      Steps model functionEntry
        (.calling (.internal (clight1DecFunction pointer ids)) [x, y]
          (.call (some temporary) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set temporary result)
          finalMemory) := by
  have body := clight1DecFunction_body pointer ids
  rw [decStatement] at body
  have bothArguments := arguments.list
  obtain ⟨callTraces, callSteps⟩ := call
    (.sequence (.return (some (.tempVariable ids.callTemporary boolType)))
      (.call (some temporary) caller callerLocals callerTemps continuation))
  apply Exists.intro
  clight_steps [entry, body, classifyCompare, evalCompare, bothArguments, findCompare,
    compareType, callSteps, returnCast, freeLocals]

/--
The Clight1 `lean_scalar_to_int` in any Clight model, entered on `x` at the parameter `first`
and the temporary `temporary`, at the return type `returnType`, whatever `lean_unbox` at `unbox`
is: `sizeof(void *) == 8` is true, the function `unboxFundef` found at `unbox` has the type of
`lean_unbox` and its call on `[x]` runs from every caller frame back to the caller with `unboxed`
in the call's temporary, in `unboxMemory`, by the traces `unboxTraces` (`unboxSteps`), and the
function returns `returned`, the cast to `returnType` of `result`, the casts of `unboxed` from
`size_t` to `unsigned` and to `int`, and frees its parameter. The traces do not depend on the
caller frame. `clight1_scalarToInt_steps` is the external `lean_unbox` of the contract header.
-/
theorem clight1_scalarToInt_steps_of_unboxSteps {model : Model}
    {functionEntry : FunctionEntry model}
    {pointer returnType : Clight.CType} {unbox first temporary : Clight.Ident}
    {unboxFundef : Clight.Fundef}
    {x wordSize unboxed unsignedValue result returned : model.Value}
    {unboxTraces : List model.Trace}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory unboxMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1ScalarToIntFunction pointer unbox first temporary returnType) [x]
        initialMemory locals temps bodyMemory)
    (wordSizeComparison :
      model.binary .equal (model.sizeValue (model.sizeOf (.pointer .void Clight.noAttr)))
          ScalarClight.uint64Type (model.intValue (UInt32.ofNat 8)) signedIntType bodyMemory =
        some wordSize)
    (wordSizeTrue : model.boolValue wordSize signedIntType bodyMemory = some true)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable first pointer) x)
    (argumentCast : model.cast x pointer pointer bodyMemory = some x)
    (classifyUnbox :
      model.classifyFunction (unboxType pointer) =
        some ([pointer], ScalarClight.uint64Type, Clight.defaultCallingConvention))
    (unboxFunction :
      ∃ value : model.Value,
        (∀ temps : TempEnvironment model,
          EvalExpr model locals temps bodyMemory (.variable unbox (unboxType pointer)) value) ∧
        model.findFunction value = some unboxFundef)
    (unboxFundefType :
      fundefType unboxFundef =
        .function [pointer] ScalarClight.uint64Type Clight.defaultCallingConvention)
    (unboxSteps : ∀ (function : Clight.Function) (target : Clight.Ident)
      (locals : LocalEnvironment model) (temps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling unboxFundef [x] (.call (some target) function locals temps continuation)
          bodyMemory)
        unboxTraces
        (.executing function .skip continuation locals (temps.set target unboxed) unboxMemory))
    (unsignedCast :
      model.cast unboxed ScalarClight.uint64Type ScalarClight.uint32Type unboxMemory =
        some unsignedValue)
    (signedCast :
      model.cast unsignedValue ScalarClight.uint32Type signedIntType unboxMemory = some result)
    (returnCast : model.cast result signedIntType returnType unboxMemory = some returned)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) unboxMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling
          (.internal (clight1ScalarToIntFunction pointer unbox first temporary returnType)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target returned)
          finalMemory) := by
  have body : (clight1ScalarToIntFunction pointer unbox first temporary returnType).body =
      scalarToIntStatement pointer unbox temporary (.variable first pointer) := rfl
  rw [scalarToIntStatement] at body
  obtain ⟨unboxValue, evalUnbox, findUnbox⟩ := unboxFunction
  have unboxArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable first pointer] [pointer] [x] :=
    fun temps => .cons (argument temps) argumentCast .nil
  have wordSizeEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory wordSizeTest wordSize :=
    fun _ => .binary .sizeOf .constInt wordSizeComparison
  have resultEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set temporary unboxed) unboxMemory
        (.cast (.cast (.tempVariable temporary ScalarClight.uint64Type) ScalarClight.uint32Type)
          signedIntType) result :=
    fun _ => .cast (.cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self unsignedCast)
      signedCast
  apply Exists.intro
  intro caller target callerLocals callerTemps continuation
  clight_steps [entry, body, wordSizeEval, wordSizeTrue, classifyUnbox, evalUnbox, findUnbox,
    unboxFundefType, unboxArgument, unboxSteps, resultEval, returnCast, freeLocals]

/--
The Clight1 `lean_scalar_to_int` in any Clight model, entered on `x` at the parameter `first`
and the temporary `temporary`, at the return type `returnType` (`int`, or `int64_t` for
`lean_scalar_to_int64`): `sizeof(void *) == 8` is true, the external `unboxExternal`
found at `unbox` returns `unboxed` on `[x]` without an event or a memory change, and the
function returns `returned`, the cast to `returnType` of `result`, the casts of `unboxed` from
`size_t` to `unsigned` and to `int`, and frees its parameter. The traces do not depend on the
caller frame (`clight1_scalarToInt_steps_of_unboxSteps`).
-/
theorem clight1_scalarToInt_steps {model : Model} {functionEntry : FunctionEntry model}
    {pointer returnType : Clight.CType} {unbox first temporary : Clight.Ident}
    {unboxExternal : Clight.ExternalFunction}
    {x wordSize unboxed unsignedValue result returned : model.Value}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1ScalarToIntFunction pointer unbox first temporary returnType) [x]
        initialMemory locals temps bodyMemory)
    (wordSizeComparison :
      model.binary .equal (model.sizeValue (model.sizeOf (.pointer .void Clight.noAttr)))
          ScalarClight.uint64Type (model.intValue (UInt32.ofNat 8)) signedIntType bodyMemory =
        some wordSize)
    (wordSizeTrue : model.boolValue wordSize signedIntType bodyMemory = some true)
    (argument : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory (.variable first pointer) x)
    (argumentCast : model.cast x pointer pointer bodyMemory = some x)
    (classifyUnbox :
      model.classifyFunction (unboxType pointer) =
        some ([pointer], ScalarClight.uint64Type, Clight.defaultCallingConvention))
    (unboxFunction :
      ∃ value : model.Value,
        (∀ temps : TempEnvironment model,
          EvalExpr model locals temps bodyMemory (.variable unbox (unboxType pointer)) value) ∧
        model.findFunction value =
          some (.external unboxExternal [pointer] ScalarClight.uint64Type
            Clight.defaultCallingConvention))
    (unboxCall :
      model.externalCall unboxExternal [x] bodyMemory model.emptyTrace unboxed bodyMemory)
    (unsignedCast :
      model.cast unboxed ScalarClight.uint64Type ScalarClight.uint32Type bodyMemory =
        some unsignedValue)
    (signedCast :
      model.cast unsignedValue ScalarClight.uint32Type signedIntType bodyMemory = some result)
    (returnCast : model.cast result signedIntType returnType bodyMemory = some returned)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) bodyMemory finalMemory) :
    ∃ traces, ∀ (caller : Clight.Function) (target : Clight.Ident)
      (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
      (continuation : Continuation model),
      Steps model functionEntry
        (.calling
          (.internal (clight1ScalarToIntFunction pointer unbox first temporary returnType)) [x]
          (.call (some target) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set target returned)
          finalMemory) := by
  obtain ⟨unboxValue, evalUnbox, findUnbox⟩ := unboxFunction
  exact clight1_scalarToInt_steps_of_unboxSteps entry wordSizeComparison wordSizeTrue argument
    argumentCast classifyUnbox ⟨unboxValue, evalUnbox, findUnbox⟩ rfl
    (fun _ _ _ _ _ => .cons (.externalFunction unboxCall) (.cons .returnState (.refl _)))
    unsignedCast signedCast returnCast freeLocals

/--
The scalar branch of the Clight1 `lean_int_lt` or `lean_int_le` in any Clight model: both
`lean_is_scalar` calls answer true; the function value `scalarToIntValue` of `lean_scalar_to_int`
finds `scalarToInt`, whose call on `x` returns `firstInt` in `firstMemory` (`firstCall`), and
whose call on `y`, read again in `firstMemory`, returns `secondInt` in `secondMemory`
(`secondCall`); the function returns the cast of `firstInt operation secondInt` to `bool` and
frees its parameters.
-/
theorem clight1_compare_int_steps {model : Model} {functionEntry : FunctionEntry model}
    {operation : Clight.BinaryOperation} {pointer : Clight.CType} {ids : Identifiers}
    {big : Clight.ExternalFunction} {scalarToInt : Clight.Function}
    {x y scalarToIntValue firstInt secondInt result : model.Value}
    {firstTraces secondTraces : List model.Trace}
    {locals : LocalEnvironment model} {temps : TempEnvironment model}
    {initialMemory bodyMemory firstMemory secondMemory finalMemory : model.Memory}
    (entry :
      functionEntry (clight1CompareFunction .int operation pointer ids) [x, y] initialMemory
        locals temps bodyMemory)
    (environment : Environment model locals bodyMemory pointer ids big x y)
    (first : ∃ answer, IsScalarAnswer model bodyMemory x answer ∧
      model.boolValue answer uint8Type bodyMemory = some true)
    (second : ∃ answer both, IsScalarAnswer model bodyMemory y answer ∧
      model.cast answer uint8Type boolType bodyMemory = some both ∧
      model.boolValue both signedIntType bodyMemory = some true)
    (classifyScalarToInt :
      model.classifyFunction (scalarToIntType pointer) =
        some ([pointer], signedIntType, Clight.defaultCallingConvention))
    (evalScalarToInt : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps bodyMemory
        (.variable ids.scalarToInt (scalarToIntType pointer)) scalarToIntValue)
    (evalScalarToIntAgain : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps firstMemory
        (.variable ids.scalarToInt (scalarToIntType pointer)) scalarToIntValue)
    (findScalarToInt : model.findFunction scalarToIntValue = some (.internal scalarToInt))
    (scalarToIntType_eq : fundefType (.internal scalarToInt) = scalarToIntType pointer)
    (firstCall : ∀ (temps : TempEnvironment model) (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal scalarToInt) [x]
          (.call (some ids.firstIntTemporary) (clight1CompareFunction .int operation pointer ids)
            locals temps continuation) bodyMemory)
        firstTraces
        (.executing (clight1CompareFunction .int operation pointer ids) .skip continuation
          locals (temps.set ids.firstIntTemporary firstInt) firstMemory))
    (secondAgain : ∀ temps : TempEnvironment model,
      EvalExpr model locals temps firstMemory (.variable ids.second pointer) y)
    (secondCastAgain : model.cast y pointer pointer firstMemory = some y)
    (secondCall : ∀ (temps : TempEnvironment model) (continuation : Continuation model),
      Steps model functionEntry
        (.calling (.internal scalarToInt) [y]
          (.call (some ids.secondIntTemporary)
            (clight1CompareFunction .int operation pointer ids) locals temps continuation)
          firstMemory)
        secondTraces
        (.executing (clight1CompareFunction .int operation pointer ids) .skip continuation
          locals (temps.set ids.secondIntTemporary secondInt) secondMemory))
    (temporaries_ne : ids.firstIntTemporary ≠ ids.secondIntTemporary)
    (compare : ∃ value,
      model.binary operation firstInt signedIntType secondInt signedIntType secondMemory =
        some value ∧
      model.cast value signedIntType boolType secondMemory = some result)
    (freeLocals : model.freeLocals (model.blocksOfLocals locals) secondMemory finalMemory)
    (caller : Clight.Function) (temporary : Clight.Ident)
    (callerLocals : LocalEnvironment model) (callerTemps : TempEnvironment model)
    (continuation : Continuation model) :
    ∃ traces,
      Steps model functionEntry
        (.calling (.internal (clight1CompareFunction .int operation pointer ids)) [x, y]
          (.call (some temporary) caller callerLocals callerTemps continuation) initialMemory)
        traces
        (.executing caller .skip continuation callerLocals (callerTemps.set temporary result)
          finalMemory) := by
  have body := clight1CompareFunction_body .int operation pointer ids
  obtain ⟨isScalarValue, evalIsScalar, findIsScalar⟩ := environment.isScalarFunction
  obtain ⟨firstAnswer, firstIsScalar, firstTrue⟩ := first
  obtain ⟨secondAnswer, both, secondIsScalar, bothCast, bothTrue⟩ := second
  obtain ⟨compareValue, compare, returnCast⟩ := compare
  have firstArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.first pointer] [pointer] [x] :=
    fun temps => .cons (environment.first temps) environment.firstCast .nil
  have secondArgument : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps bodyMemory [.variable ids.second pointer] [pointer] [y] :=
    fun temps => .cons (environment.second temps) environment.secondCast .nil
  have secondArgumentAgain : ∀ temps : TempEnvironment model,
      EvalExprList model locals temps firstMemory [.variable ids.second pointer] [pointer] [y] :=
    fun temps => .cons (secondAgain temps) secondCastAgain .nil
  have bothEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals (temps.set ids.secondScalarTemporary secondAnswer) bodyMemory
        (.cast (.tempVariable ids.secondScalarTemporary uint8Type) boolType) both :=
    fun _ => .cast CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self bothCast
  have compareEval : ∀ temps : TempEnvironment model,
      EvalExpr model locals
        ((temps.set ids.firstIntTemporary firstInt).set ids.secondIntTemporary secondInt)
        secondMemory
        (.binary operation (.tempVariable ids.firstIntTemporary signedIntType)
          (.tempVariable ids.secondIntTemporary signedIntType) signedIntType) compareValue :=
    fun _ => .binary
      (.temp (by simp [TempEnvironment.set]; exact fun same => absurd same temporaries_ne))
      CertiLean.Tactic.ClightSteps.EvalExpr.temp_set_self compare
  have firstSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) firstIsScalar function
    ids.firstScalarTemporary
  have secondSteps := fun (function : Clight.Function) => AdaptedHeader.isScalar_steps
    (functionEntry := functionEntry) (objectPointerType := pointer) secondIsScalar function
    ids.secondScalarTemporary
  rw [compareStatement, fastStatement] at body
  apply Exists.intro
  clight_steps [entry, body, environment.classifyIsScalar, evalIsScalar, findIsScalar,
    firstArgument, firstSteps, firstTrue, secondArgument, secondSteps, bothEval, bothTrue,
    classifyScalarToInt, evalScalarToInt, findScalarToInt, scalarToIntType_eq, firstCall,
    evalScalarToIntAgain, secondArgumentAgain, secondCall, compareEval, returnCast, freeLocals]

end Steps

end CertiLean.EmitC.NatCompareClight
