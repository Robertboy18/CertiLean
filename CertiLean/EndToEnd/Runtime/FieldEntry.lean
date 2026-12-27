/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.EndToEnd.Entry
public import CertiLean.Simulation.Concrete.Data.Unbox

/-!
# The `int (void)` entry that calls a function and returns an expression, and the field entry

`EntryPointClight.callEntryWith callee temp function arguments result` is the `int (void)` entry
that evaluates the constants of `arguments`, calls `callee` into the temporary `temp` and returns
the expression `result`; `callEntry` is it at `result := temp`, by definition.
`callFieldEntry callee temp function arguments field` is it at `fieldRead temp _ field`,
`(uint32_t)(((uint64_t *) temp)[1 + field] >> 1)`: the unboxed word of the tagged scalar at
constructor field `field` of the object that the call returns (`lean_unbox` of `lean_ctor_get`,
inline, with no external call).

* `EndToEnd.entryProgram_runs_with`: at every checked program, runtime interface, function,
  argument list and return expression, if the call returns from every memory and every call
  continuation a value at which `result` evaluates and converts to the `int` word `word`, every
  initial state of the entry program runs to the final state with result `word`
  (`EndToEnd.RunsToFinal`). It is `EndToEnd.entryProgram_runs_on` (EndToEnd/Entry.lean) at the
  constants of `arguments`: `callEntryWith` is `callEntryOn` at them, by definition.
* `Memory.dereference_full_of_accessMode`: a whole-location read depends on the type only through
  its access mode (a `lean_object *` cell read as `unsigned long`).
* `EndToEnd.ReturnsFieldAtCalls program runtime function arguments field word`: the call returns,
  from every memory and every call continuation, a pointer to the start of a block whose 64-bit
  cell of constructor field `field` holds `lean_box(word)`, the tagged word `taggedWord word.toNat`.
* `EndToEnd.entryProgram_runs_field`: from `ReturnsFieldAtCalls` (a function with a pointer
  result), every initial state of `entryProgram program entry (callFieldEntry …)` runs to the
  final state with result `word`. Every checked program, runtime interface, function, argument
  list, field index below `2 ^ 31 - 1` and word: every field that holds a scalar boxed by tagging
  (`UInt8`, `UInt16`, `UInt32`, `Bool`, enumerations), not the heap-boxed `UInt64`, `USize` and
  floats.

`EndToEnd.WrapOf.wrapOfEntry_runs` (CertiLeanExamples/WrapOf/IncludesFor.lean) is the instance at
`wrapOf`, field `0`, at every runtime interface with
`GeneratedRuntime.IncludesOn WrapOf.CalledExternal`.
-/

@[expose] public section

namespace CertiLean.EmitC.EntryPointClight

open CertiLean.CompCert.V318

/-- The `int (void)` entry that evaluates the constants of `arguments` at their Clight types,
calls `callee` (of the type of `function`) into the temporary `temp` and returns `result`. -/
def callEntryWith (callee temp : Clight.Ident) (function : Clight.Function)
    (arguments : List CertiLean.Runtime.Scalar) (result : Clight.Expr) : Clight.Function where
  returnType := .int .i32 .signed Clight.noAttr
  callingConvention := Clight.defaultCallingConvention
  parameters := []
  variables := []
  temporaries := [(temp, function.returnType)]
  body :=
    .sequence
      (.sequence .skip
        (.call (some temp) (.variable callee (ClightSemantics.functionType function))
          (arguments.map scalarConstant)))
      (.sequence .skip (.return (some result)))

/-- `(uint32_t)(((uint64_t *) temp)[1 + field] >> 1)`, `temp` of type `type`: the 64-bit cell of
constructor field `field` (byte `8 + 8 * field`) of the object `temp` points to, shifted right by
one and cut to 32 bits (`lean_unbox` of `lean_ctor_get(temp, field)`). -/
def fieldRead (temp : Clight.Ident) (type : Clight.CType) (field : Nat) : Clight.Expr :=
  .cast
    (.binary .shiftRight
      (.dereference
        (.binary .add
          (.cast (.tempVariable temp type) (ToClight.pointerType ScalarClight.uint64Type))
          (.constInt (UInt32.ofNat (field + 1)) (ToClight.intType .signed))
          (ToClight.pointerType ScalarClight.uint64Type))
        ScalarClight.uint64Type)
      (.constInt 1 ScalarClight.signedIntType) ScalarClight.uint64Type)
    ScalarClight.uint32Type

/-- The `int (void)` entry that calls `callee` and returns the unboxed tagged scalar at
constructor field `field` of the object it returns (`fieldRead`). -/
def callFieldEntry (callee temp : Clight.Ident) (function : Clight.Function)
    (arguments : List CertiLean.Runtime.Scalar) (field : Nat) : Clight.Function :=
  callEntryWith callee temp function arguments (fieldRead temp function.returnType field)

end CertiLean.EmitC.EntryPointClight

namespace CertiLean.CompCert.V318.Concrete.Memory

/-- A whole-location dereference depends on the type only through its access mode: at types with
the same `accessMode` it reads the same value (so a `lean_object *` cell read as
`unsigned long`). -/
theorem dereference_full_of_accessMode {type type' : Clight.CType} {memory : State}
    {block : Block} {offset : Offset} {value : Value}
    (same : accessMode type = accessMode type')
    (read : dereference type memory block offset .full value) :
    dereference type' memory block offset .full value := by
  unfold dereference dereferenceLocation at *
  rw [← same]
  exact read

end CertiLean.CompCert.V318.Concrete.Memory

namespace CertiLean.EndToEnd

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.ClightSemantics
open CertiLean.CompCert.V318.Concrete
open CertiLean.CompCert.V318.Concrete.Laws
open CertiLean.EmitC
open CertiLean.EmitC.EntryPointClight
open CertiLean.CompCert.V318.Concrete.Runtime (taggedWord)

/-- **The entry that calls a function and returns an expression runs from every initial state to
its result.** Let `callee` name the internal function `function` in the definitions of `program`,
whose names are distinct, and `entry` name none of them; let `function` take parameters of the
Clight types of `arguments`. If the call of `function` on `arguments` at the runtime interface
`runtime` returns, from every memory and every call continuation, a value `value` at which
`result` evaluates (in the entry's frame: no locals, `temp` holding `value`, the final memory of
the call) to a value whose conversion to `int` is the word `word`, then every initial state of
`entryProgram program entry (callEntryWith callee temp function arguments result)` at `runtime`
runs by the Clight steps of the concrete model at `Clight1FunctionEntry` to a final state with
result `word` (`RunsToFinal`). The entry's own steps call no external function; the traces are
not stated. -/
theorem entryProgram_runs_with {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {result : Clight.Expr} {word : UInt32}
    (returns : ∀ (initialMemory : Memory.State)
      (continuation : Continuation (clightModel program runtime)), continuation.IsCall →
        ∃ traces finalMemory value,
          Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
            (.calling (.internal function) (arguments.map scalarValue) continuation
              initialMemory)
            traces (.returning value continuation.callContinuation finalMemory) ∧
          ∀ temps : TempEnvironment (clightModel program runtime), temps temp = some value →
            ∃ resultValue,
              EvalExpr (clightModel program runtime)
                (emptyLocalEnvironment (clightModel program runtime)) temps finalMemory result
                resultValue ∧
              (clightModel program runtime).cast resultValue result.typeOf
                (.int .i32 .signed Clight.noAttr) finalMemory = some (.int word))
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (parameterTypes : function.parameters.map Prod.snd = arguments.map scalarCType)
    (state : State
      (clightModel (entryProgram program entry (callEntryWith callee temp function arguments
        result)) runtime))
    (initial : InitialState
      (clightModel (entryProgram program entry (callEntryWith callee temp function arguments
        result)) runtime)
      (entryProgram program entry (callEntryWith callee temp function arguments result)).input
      state) :
    RunsToFinal (entryProgram program entry (callEntryWith callee temp function arguments result))
      runtime state word :=
  entryProgram_runs_on (arguments := arguments.map scalarConstant)
    (fun locals temps memory =>
      parameterTypes ▸ evalExprList_scalarConstant locals temps memory arguments)
    returns member namesNodup fresh state initial

/-- The call of `function` on `arguments` at the runtime interface `runtime` returns, from every
memory and every call continuation, a pointer to the start of a block whose 64-bit cell of
constructor field `field` (byte `8 + 8 * field`, read as `unsigned long`) holds `lean_box(word)`,
the tagged word `taggedWord word.toNat`. -/
def ReturnsFieldAtCalls (program : CheckedProgram) (runtime : Concrete.Runtime.Interface)
    (function : Clight.Function) (arguments : List CertiLean.Runtime.Scalar) (field : Nat)
    (word : UInt32) : Prop :=
  ∀ (initialMemory : Memory.State)
    (continuation : Continuation (clightModel program runtime)),
    continuation.IsCall →
    ∃ traces finalMemory block,
      Steps (clightModel program runtime) (Clight1FunctionEntry program runtime)
        (.calling (.internal function) (arguments.map scalarValue) continuation initialMemory)
        traces (.returning (.pointer block Offset.zero) continuation.callContinuation finalMemory) ∧
      Memory.dereference ScalarClight.uint64Type finalMemory block
        (Runtime.Layout.constructorObjectFieldOffset field) .full (.long (taggedWord word.toNat))

/-- **The field entry runs from every initial state to the unboxed word of the field.** Let
`callee` name the internal function `function` of `program` (names distinct), `entry` name none
of them, `function` take parameters of the Clight types of `arguments` and return a pointer type.
If the call returns, from every memory and every call continuation at `runtime`, an object whose
constructor field `field` (below `2 ^ 31 - 1`) holds `lean_box(word)`
(`ReturnsFieldAtCalls`), every initial state of
`entryProgram program entry (callFieldEntry callee temp function arguments field)` at `runtime`
runs to a final state with result `word` (`RunsToFinal`): `entryProgram_runs_with` at
`fieldRead`, whose cast, pointer addition, load, shift and cut evaluate to `word`. -/
theorem entryProgram_runs_field {program : CheckedProgram}
    {runtime : Concrete.Runtime.Interface}
    {callee entry temp : Clight.Ident}
    {function : Clight.Function} {arguments : List CertiLean.Runtime.Scalar}
    {field : Nat} {word : UInt32} {element : Clight.CType} {attr : Clight.Attr}
    (returns : ReturnsFieldAtCalls program runtime function arguments field word)
    (member : (callee, .function (.internal function)) ∈ program.input.definitions)
    (namesNodup : (program.input.definitions.map Prod.fst).Nodup)
    (fresh : entry ∉ program.input.definitions.map Prod.fst)
    (parameterTypes : function.parameters.map Prod.snd = arguments.map scalarCType)
    (returnType : function.returnType = .pointer element attr)
    (fits : field + 1 < 2 ^ 31)
    (state : State
      (clightModel (entryProgram program entry (callFieldEntry callee temp function arguments
        field)) runtime))
    (initial : InitialState
      (clightModel (entryProgram program entry (callFieldEntry callee temp function arguments
        field)) runtime)
      (entryProgram program entry (callFieldEntry callee temp function arguments field)).input
      state) :
    RunsToFinal (entryProgram program entry (callFieldEntry callee temp function arguments field))
      runtime state word := by
  refine entryProgram_runs_with (fun initialMemory continuation call => ?_) member namesNodup
    fresh parameterTypes state initial
  obtain ⟨traces, finalMemory, block, run, read⟩ := returns initialMemory continuation call
  refine ⟨traces, finalMemory, .pointer block Offset.zero, run, fun temps lookup => ?_⟩
  have offset :
      RuntimeRefinement.boxedArgumentElementOffset (clightModel program runtime) ScalarClight.uint64Type
          Offset.zero (field + 1) = Runtime.Layout.constructorObjectFieldOffset field := by
    show Offset.add Offset.zero (Offset.ofInt ((8 : Int) * Int.ofNat (field + 1))) =
      Offset.ofInt (Int.ofNat (8 + 8 * field))
    rw [Offset.zero_add]
    congr 1
    simp only [Int.ofNat_eq_natCast]
    omega
  have added := (generatedPointerAddition program runtime LP64ClightContext.context rfl).intLiteral
    finalMemory block Offset.zero ScalarClight.uint64Type (field + 1) fits
  rw [offset] at added
  have fitsWord : word.toNat < 2 ^ 63 := by have := word.toNat_lt; omega
  refine ⟨.int (UInt32.ofNat word.toNat), ?_, ?_⟩
  · refine .cast (.binary (.lvalue (.dereference (.binary (.cast (.temp lookup) ?_) .constInt
      added)) read) .constInt
      (GeneratedMain.Clight1Execution.Scalar.taggedShift program runtime finalMemory fitsWord))
      (GeneratedMain.Clight1Execution.Scalar.untaggedUInt32ResultCast program runtime
        finalMemory word.toNat)
    rw [returnType]
    rfl
  · rw [UInt32.ofNat_toNat]
    rfl

end CertiLean.EndToEnd
