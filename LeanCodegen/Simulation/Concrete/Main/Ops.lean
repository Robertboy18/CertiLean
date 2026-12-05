/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

import LeanCodegen.Runtime.Concrete.Alloc
import LeanCodegen.Runtime.Concrete.Value
import LeanCodegen.Simulation.Contract.Main

/-!
# Concrete generated-main runtime

The generated-main runtime layer on the concrete external-call interface, its
configuration, and the result representations it needs.
-/

/-!
## Concrete generated-main runtime layer

This module adds the fixed generated-main runtime operations to any existing
concrete external-call interface. The layer uses the exact operation
descriptors reconstructed from the pinned Lean header, together with the
process-entry call `lean_setup_args` of generated `main` and the runtime
initializer (`lean_initialize` or `lean_initialize_runtime_module`) and the
imported module initializers that a Lean 4.35 module initializer calls, with
the external `lean_io_result_is_error` its guards call. An
imported initializer allocates its `IO.Result.ok ()` result; every other rule
leaves CompCert-visible memory unchanged. Argument, initialization and
task-manager state and diagnostic output remain runtime-owned effects.

The representation predicates are intentionally explicit inputs. A separate
layout module proves them from concrete Lean object headers and constructor
fields.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- Concrete value and memory representations observed by generated `main`. -/
structure Representation where
  RepresentsResult :
    Value → Memory.State → GeneratedMainRuntimeContract.IOResultView Value → Prop
  RepresentsUInt32 :
    Value → Memory.State → UInt32 → Prop
  resultView_unique :
    ∀ {result memory left right},
      RepresentsResult result memory left →
      RepresentsResult result memory right →
      left = right
  uint32_unique :
    ∀ {boxed memory left right},
      RepresentsUInt32 boxed memory left →
      RepresentsUInt32 boxed memory right →
      left = right

/--
Runtime-owned effects not represented by CompCert memory.

Only error reporting is externally observable here. Initialization and task
manager changes produce the base interface's empty trace.
-/
structure Layer (base : Runtime.Interface) extends Representation where
  showErrorTrace : Value → base.Trace

/--
The external function CompCert emits for the declaration
`char ** lean_setup_args(int argc, char ** argv)` of generated `main`.
-/
def setupArgumentsExternal (context : ToClight.Context) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context "lean_setup_args"
    (ToClight.externalSignature
      [EntryAdapter.signedIntType,
        LeanCodegen.EmitC.GeneratedMain.argumentVectorType
          context.target.charSignedness]
      (LeanCodegen.EmitC.GeneratedMain.argumentVectorType
        context.target.charSignedness)
      Clight.defaultCallingConvention)

/--
The external function CompCert emits for the runtime-initializer declaration
`void name();` of a module initializer.
-/
def runtimeInitializationExternal
    (context : ToClight.Context) (name : String) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context name
    (ToClight.externalSignature [] .void ToClight.unprototypedCallingConvention)

/--
The external function CompCert emits for the declaration
`lean_object * name(uint8_t builtin);` of an imported module initializer.
-/
def importedInitializerExternal
    (context : ToClight.Context) (name : String) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context name
    (ToClight.externalSignature
      [LeanCodegen.EmitC.ScalarClight.uint8Type]
      (LeanCodegen.EmitC.GeneratedMain.objectPointerType context)
      Clight.defaultCallingConvention)

/--
The external function CompCert emits for the header declaration
`bool lean_io_result_is_error(lean_object * r);`.
-/
def resultIsErrorExternal (context : ToClight.Context) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context "lean_io_result_is_error"
    (ToClight.externalSignature
      [LeanCodegen.EmitC.GeneratedMain.objectPointerType context]
      (.int .ibool .unsigned Clight.noAttr)
      Clight.defaultCallingConvention)

/--
The external function CompCert emits for the header declaration
`void lean_mark_persistent(lean_object * o);` (`lean.h:790`), which a module initializer calls on
each closed object constant it stores.
-/
def markPersistentExternal (context : ToClight.Context) :
    Clight.ExternalFunction :=
  ToClight.externalFunction context "lean_mark_persistent"
    (ToClight.externalSignature
      [LeanCodegen.EmitC.GeneratedMain.objectPointerType context]
      .void Clight.defaultCallingConvention)

/-- Generated-main calls contributed by one concrete runtime layer. -/
inductive Call
    (base : Runtime.Interface)
    (context : ToClight.Context)
    (layer : Layer base) :
    Clight.ExternalFunction → List Value → Memory.State →
      base.Trace → Value → Memory.State → Prop
  /--
  `lean_setup_args(0, argv)` returns `argv`. With no argument (the only call
  the entry adapter makes), libuv's `uv_setup_args` keeps the vector; for a
  positive `argc` it returns a copy, which this rule does not describe.
  -/
  | setupArguments {argv : Value} (memory) :
      Call base context layer (setupArgumentsExternal context)
        [.int 0, argv] memory base.emptyTrace argv memory
  /-- `lean_initialize()` initializes the runtime and the `Lean` package. -/
  | initialize (memory) :
      Call base context layer
        (runtimeInitializationExternal context "lean_initialize")
        [] memory base.emptyTrace .undefined memory
  /-- `lean_initialize_runtime_module()` initializes the runtime. -/
  | initializeRuntimeModule (memory) :
      Call base context layer
        (runtimeInitializationExternal context
          "lean_initialize_runtime_module")
        [] memory base.emptyTrace .undefined memory
  /--
  An imported module initializer `lean_object * name(uint8_t builtin)` returns
  `lean_io_result_mk_ok(lean_box(0))` (`lean.h:3190-3194`): a fresh object
  allocated as by `lean_alloc_ctor(0, 1, 0)` whose object field `0` (byte
  offset 8) holds `lean_box(0)`, the word `1`. The state of the imported
  module (its initialization flag, its persistent objects and the
  initializers it calls in turn) is runtime-owned and outside CompCert memory.
  The rule describes a successful initialization only.
  -/
  | importedInitializer {name : String} {builtin : Value}
      {memory allocatedMemory finalMemory : Memory.State}
      (name_startsWith : name.startsWith "initialize_" = true)
      (allocation :
        ConstructorAllocationMemory memory allocatedMemory 0 1 0 0)
      (payload :
        allocatedMemory.store .int64 memory.nextBlock 8 (.long 1) =
          some finalMemory) :
      Call base context layer (importedInitializerExternal context name)
        [builtin] memory base.emptyTrace
        (.pointer memory.nextBlock Offset.zero) finalMemory
  /--
  `lean_io_mark_end_initialization()` ends the initialization phase; it
  changes runtime-owned state only.
  -/
  | markEndInitialization (memory) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .markEndInitialization)
        [] memory base.emptyTrace .undefined memory
  /-- `lean_io_result_is_ok(r)` returns `1` for an `IO.Result.ok`. -/
  | resultIsOk_ok
      {result memory payload}
      (representation :
        layer.RepresentsResult result memory (.ok payload)) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .resultIsOk)
        [result] memory base.emptyTrace
        (.int Word32.one) memory
  /-- `lean_io_result_is_ok(r)` returns `0` for an `IO.Result.error`. -/
  | resultIsOk_error
      {result memory error}
      (representation :
        layer.RepresentsResult result memory (.error error)) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .resultIsOk)
        [result] memory base.emptyTrace
        (.int Word32.zero) memory
  /--
  `lean_io_result_is_error(r)` returns `0` for an `IO.Result.ok`
  (`lean.h:3176`: `lean_ptr_tag(r) == 1`).
  -/
  | resultIsError_ok
      {result memory payload}
      (representation :
        layer.RepresentsResult result memory (.ok payload)) :
      Call base context layer (resultIsErrorExternal context)
        [result] memory base.emptyTrace (.int Word32.zero) memory
  /--
  `lean_io_result_is_error(r)` returns `1` for an `IO.Result.error`
  (`lean.h:3176`).
  -/
  | resultIsError_error
      {result memory error}
      (representation :
        layer.RepresentsResult result memory (.error error)) :
      Call base context layer (resultIsErrorExternal context)
        [result] memory base.emptyTrace (.int Word32.one) memory
  /--
  `lean_init_task_manager()` starts the task manager; it changes
  runtime-owned state only.
  -/
  | initializeTaskManager (memory) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .initializeTaskManager)
        [] memory base.emptyTrace .undefined memory
  /--
  `lean_finalize_task_manager()` stops the task manager; it changes
  runtime-owned state only.
  -/
  | finalizeTaskManager (memory) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .finalizeTaskManager)
        [] memory base.emptyTrace .undefined memory
  /-- `lean_io_result_get_value(r)` returns the payload of an `IO.Result.ok`. -/
  | resultGetValue
      {result memory payload}
      (representation :
        layer.RepresentsResult result memory (.ok payload)) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .resultGetValue)
        [result] memory base.emptyTrace payload memory
  /-- `lean_unbox_uint32(b)` returns the `UInt32` that `b` represents. -/
  | unboxUInt32
      {boxed memory value}
      (representation :
        layer.RepresentsUInt32 boxed memory value) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .unboxUInt32)
        [boxed] memory base.emptyTrace (.int value) memory
  /--
  `lean_io_result_show_error(r)` reports the error of an `IO.Result.error`;
  its only effect is the layer's diagnostic trace of the error.
  -/
  | resultShowError
      {result memory error}
      (representation :
        layer.RepresentsResult result memory (.error error)) :
      Call base context layer
        (GeneratedMainRuntimeHeaderClight.Operation.external
          context .resultShowError)
        [result] memory (layer.showErrorTrace error) .undefined memory
  /--
  `lean_mark_persistent(o)` on a tagged scalar word `o` (odd, `lean_is_scalar`) returns with no
  event and memory unchanged: the runtime marks heap objects only, and its worklist is
  runtime-owned and outside CompCert memory. The rule describes scalar arguments only; a heap
  object has no transition.
  -/
  | markPersistentScalar {word : UInt64} (memory)
      (odd : word % 2 = 1) :
      Call base context layer (markPersistentExternal context)
        [.long word] memory base.emptyTrace .undefined memory

/-- Add generated-main rules without disturbing an existing runtime relation. -/
def extend
    (base : Runtime.Interface)
    (context : ToClight.Context)
    (layer : Layer base) :
    Runtime.Interface where
  Trace := base.Trace
  emptyTrace := base.emptyTrace
  externalCall :=
    fun external arguments memory trace result finalMemory =>
      base.externalCall external arguments memory trace result finalMemory ∨
        Call base context layer external arguments memory trace result
          finalMemory

/-- Every layer rule is an execution of the extended runtime interface. -/
theorem call_external
    {base : Runtime.Interface}
    {context : ToClight.Context}
    {layer : Layer base}
    {external : Clight.ExternalFunction}
    {arguments : List Value}
    {memory finalMemory : Memory.State}
    {trace : base.Trace}
    {result : Value}
    (call :
      Call base context layer external arguments memory trace result
        finalMemory) :
    (extend base context layer).externalCall external arguments memory
      trace result finalMemory :=
  Or.inr call

private def preservingExecution
    (program : CheckedProgram)
    (base : Runtime.Interface)
    (context : ToClight.Context)
    (layer : Layer base)
    (operation : GeneratedMainRuntimeHeaderClight.Operation)
    (arguments : List Value)
    (memory : Memory.State)
    (trace : base.Trace)
    (result : Value)
    (call :
      Call base context layer (operation.external context) arguments
        memory trace result memory) :
    GeneratedMainRuntimeContract.PreservingExecution
      (clightModel program (extend base context layer))
      context operation arguments memory where
  execution := {
    trace
    resultValue := result
    finalMemory := memory
    externalCall := call_external call
  }
  finalMemory_eq := rfl
  preserves := ClightSemantics.MemoryPreservesDereferences.refl

/--
The concrete generated-main layer supplies the complete operation contract.
-/
def contract
    (program : CheckedProgram)
    (base : Runtime.Interface)
    (context : ToClight.Context)
    (layer : Layer base) :
    GeneratedMainRuntimeContract.Contract
      (clightModel program (extend base context layer)) context where
  RepresentsResult := layer.RepresentsResult
  RepresentsUInt32 := layer.RepresentsUInt32
  resultView_unique := layer.resultView_unique
  uint32_unique := layer.uint32_unique
  markEndInitialization := fun memory =>
    preservingExecution program base context layer
      .markEndInitialization [] memory base.emptyTrace .undefined
      (.markEndInitialization memory)
  initializeTaskManager := fun memory =>
    preservingExecution program base context layer
      .initializeTaskManager [] memory base.emptyTrace .undefined
      (.initializeTaskManager memory)
  finalizeTaskManager := fun memory =>
    preservingExecution program base context layer
      .finalizeTaskManager [] memory base.emptyTrace .undefined
      (.finalizeTaskManager memory)
  resultIsOk_ok := by
    intro result memory payload representation
    exact {
      preserving :=
        preservingExecution program base context layer
          .resultIsOk [result] memory base.emptyTrace
          (.int Word32.one)
          (.resultIsOk_ok representation)
      resultBoolean := by
        rfl
    }
  resultIsOk_error := by
    intro result memory error representation
    exact {
      preserving :=
        preservingExecution program base context layer
          .resultIsOk [result] memory base.emptyTrace
          (.int Word32.zero)
          (.resultIsOk_error representation)
      resultBoolean := by
        rfl
    }
  resultGetValue := by
    intro result memory payload representation
    exact {
      preserving :=
        preservingExecution program base context layer
          .resultGetValue [result] memory base.emptyTrace payload
          (.resultGetValue representation)
      result_eq := rfl
    }
  unboxUInt32 := by
    intro boxed memory value representation
    exact {
      preserving :=
        preservingExecution program base context layer
          .unboxUInt32 [boxed] memory base.emptyTrace (.int value)
          (.unboxUInt32 representation)
      result_eq := rfl
    }
  resultShowError := by
    intro result memory error representation
    exact
      preservingExecution program base context layer
        .resultShowError [result] memory (layer.showErrorTrace error)
        .undefined (.resultShowError representation)

end LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain

/-!
## Concrete generated-main result representations

This module discharges the representation inputs of the generated-main
runtime layer for the pinned Lean 4.35.0 LP64 object layout.

An `IO.Result` is represented by a heap constructor. Its constructor tag is
the eight-bit field at byte four of the object header, and object field zero
is the pointer-sized slot at byte eight. A boxed `UInt32` is the exact odd
64-bit word produced by `lean_box_uint32` on the pinned target.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC
open LeanCodegen.CompCert.V318.Concrete.Runtime (taggedWord)

/-- The semantic view of an `IO.Result` value, `GeneratedMainRuntimeContract.IOResultView`. -/
abbrev IOResultView :=
  GeneratedMainRuntimeContract.IOResultView

/-- Semantic constructor tag used by the pinned `IO.Result` representation. -/
def IOResultView.tag :
    IOResultView Value → UInt32
  | .ok _ => Word32.zero
  | .error _ => Word32.one

/-- The sole object field carried by either `IO.Result` constructor. -/
def IOResultView.payload :
    IOResultView Value → Value
  | .ok value
  | .error value => value

/-- Boolean observed by the generated `lean_io_result_is_ok` wrapper. -/
def IOResultView.isOk :
    IOResultView Value → Bool
  | .ok _ => true
  | .error _ => false

/-- Two `IO.Result` views with the same tag and the same payload are equal. -/
theorem IOResultView.ext
    {left right : IOResultView Value}
    (tag_eq : left.tag = right.tag)
    (payload_eq : left.payload = right.payload) :
    left = right := by
  cases left <;> cases right
  case ok.ok =>
    cases payload_eq
    rfl
  case ok.error =>
    exact False.elim ((by decide : Word32.zero ≠ Word32.one) tag_eq)
  case error.ok =>
    exact False.elim ((by decide : Word32.one ≠ Word32.zero) tag_eq)
  case error.error =>
    cases payload_eq
    rfl

/--
Concrete CompCert-memory representation of one generated-main `IO.Result`.

The two reads are exactly the inline operations used by
`lean_io_result_is_ok` and `lean_io_result_get_value`. The payload is also
canonical for `lean_object *`, which records the value-form invariant needed
by the generated C return cast.
-/
def Result
    (ids : ProjectionHeaderClight.Identifiers)
    (result : Value)
    (memory : Memory.State)
    (view : IOResultView Value) : Prop :=
  ∃ block offset,
    result = .pointer block offset ∧
      memory.validBlock block ∧
      Memory.dereference ProjectionHeaderClight.signedIntType memory block
        (Offset.add offset Runtime.Layout.packedHeaderOffset)
        (.bits .i32 .unsigned 24 8)
        (.int view.tag) ∧
      Memory.dereference
        (ProjectionHeaderClight.objectPointerType ids)
        memory block
        (Offset.add offset Runtime.Layout.constructorObjectsOffset)
        .full view.payload ∧
      Scalar.CanonicalFor
        (ProjectionHeaderClight.objectPointerType ids)
        view.payload

private theorem dereference_value_unique
    {type : Clight.CType}
    {memory : Memory.State}
    {block : Block}
    {offset : Offset}
    {bitfield : Bitfield}
    {left right : Value}
    (leftRead :
      Memory.dereference type memory block offset bitfield left)
    (rightRead :
      Memory.dereference type memory block offset bitfield right) :
    left = right := by
  unfold Memory.dereference at leftRead rightRead
  rw [leftRead] at rightRead
  exact Option.some.inj rightRead

/-- An `IO.Result` object in `memory` represents at most one view: two views it represents (`Result`) are equal. -/
theorem Result.view_unique
    {ids : ProjectionHeaderClight.Identifiers}
    {result : Value}
    {memory : Memory.State}
    {left right : IOResultView Value}
    (leftRepresentation : Result ids result memory left)
    (rightRepresentation : Result ids result memory right) :
    left = right := by
  rcases leftRepresentation with
    ⟨leftBlock, leftOffset, leftResult, _leftValid, leftTag, leftPayload,
      _leftPayloadCanonical⟩
  rcases rightRepresentation with
    ⟨rightBlock, rightOffset, rightResult, _rightValid, rightTag,
      rightPayload, _rightPayloadCanonical⟩
  have pointer_eq :
      Value.pointer leftBlock leftOffset =
        Value.pointer rightBlock rightOffset :=
    leftResult.symm.trans rightResult
  injection pointer_eq with block_eq offset_eq
  subst rightBlock
  subst rightOffset
  have tagValue_eq :
      Value.int left.tag = Value.int right.tag :=
    dereference_value_unique leftTag rightTag
  injection tagValue_eq with tag_eq
  apply IOResultView.ext tag_eq
  exact dereference_value_unique leftPayload rightPayload

/--
A represented `IO.Result` at `block` stays represented in a later memory that
agrees with the earlier one at `block` and in which `block` is valid.
-/
theorem Result.ofAgreesAt
    {ids : ProjectionHeaderClight.Identifiers}
    {block : Block}
    {offset : Offset}
    {memory later : Memory.State}
    {view : IOResultView Value}
    (representation : Result ids (.pointer block offset) memory view)
    (agreement : memory.AgreesAt later block)
    (valid : later.validBlock block) :
    Result ids (.pointer block offset) later view := by
  obtain ⟨resultBlock, resultOffset, result_eq, _valid, tag, payload,
    canonical⟩ := representation
  cases result_eq
  refine ⟨block, offset, rfl, valid, ?_, ?_, canonical⟩
  · unfold Memory.dereference at tag ⊢
    rw [← agreement.dereferenceLocation]
    exact tag
  · unfold Memory.dereference at payload ⊢
    rw [← agreement.dereferenceLocation]
    exact payload

/-- The exact odd pointer-sized word `taggedWord value.toNat` that `lean_box_uint32` produces on
LP64, as a number. -/
theorem taggedWord_uint32_toNat (value : UInt32) :
    (taggedWord value.toNat).toNat =
      2 * value.toNat + 1 := by
  simp only [taggedWord, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt]
  have value_lt := value.toNat_lt
  omega

/-- `taggedWord` is injective on the naturals of `UInt32` words. -/
theorem taggedWord_uint32_inj {left right : UInt32}
    (equality : taggedWord left.toNat = taggedWord right.toNat) :
    left = right := by
  apply UInt32.toNat.inj
  have word_eq := congrArg UInt64.toNat equality
  rw [taggedWord_uint32_toNat, taggedWord_uint32_toNat] at word_eq
  omega

/--
Concrete representation of a boxed `UInt32`.

CompCert represents the integer-valued `lean_object *` as `Vlong` on the
pinned 64-bit target. The memory index is retained to match the generated-main
contract even though tagged immediates do not dereference memory.
-/
def BoxedUInt32
    (boxed : Value)
    (_memory : Memory.State)
    (value : UInt32) : Prop :=
  boxed = .long (taggedWord value.toNat)

/-- A boxed `UInt32` value represents at most one word: two words it represents (`BoxedUInt32`) are equal. -/
theorem BoxedUInt32.value_unique
    {boxed : Value}
    {memory : Memory.State}
    {left right : UInt32}
    (leftRepresentation : BoxedUInt32 boxed memory left)
    (rightRepresentation : BoxedUInt32 boxed memory right) :
    left = right := by
  have wordValue_eq :
      Value.long (taggedWord left.toNat) =
        Value.long (taggedWord right.toNat) :=
    leftRepresentation.symm.trans rightRepresentation
  injection wordValue_eq with word_eq
  exact taggedWord_uint32_inj word_eq

/-- Add the concrete representations and one diagnostic-trace policy. -/
def layer
    (base : Runtime.Interface)
    (ids : ProjectionHeaderClight.Identifiers)
    (showErrorTrace : Value → base.Trace) :
    GeneratedMain.Layer base where
  RepresentsResult := Result ids
  RepresentsUInt32 := BoxedUInt32
  resultView_unique := Result.view_unique
  uint32_unique := BoxedUInt32.value_unique
  showErrorTrace := showErrorTrace

end LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Representation

/-!
## Concrete generated-main runtime configuration

This module keeps the concrete generated-main ingredients together:

* the pre-existing external-call interface;
* the pinned Lean object-layout identifiers;
* the diagnostic trace policy;
* the extended runtime interface and concrete Clight model; and
* the generated-main contract derived from that exact model.

Keeping these values in one configuration prevents a caller from selecting a
result representation independently of the runtime interface whose calls
consume it.
-/

namespace LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration

open LeanCodegen.CompCert.V318
open LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC

/-- Runtime-owned choices needed to interpret generated `main`. -/
structure Config (base : Runtime.Interface) where
  ids : ProjectionHeaderClight.Identifiers
  showErrorTrace : Value → base.Trace

/-- Concrete layout and diagnostic policy contributed by the configuration. -/
def Config.layer
    {base : Runtime.Interface}
    (configuration : Config base) :
    GeneratedMain.Layer base :=
  Representation.layer base configuration.ids
    configuration.showErrorTrace

/-- The complete external-call interface used by generated `main`. -/
def Config.runtime
    {base : Runtime.Interface}
    (configuration : Config base)
    (context : ToClight.Context) :
    Runtime.Interface :=
  GeneratedMain.extend base context configuration.layer

/-- Concrete Clight model using the exact configured runtime interface. -/
def Config.model
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
    (context : ToClight.Context) :
    ClightSemantics.Model :=
  clightModel program (configuration.runtime context)

/--
The generated-main contract derived from the same concrete model, runtime,
layout identifiers, and trace policy.
-/
def Config.contract
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
    (context : ToClight.Context) :
    GeneratedMainRuntimeContract.Contract
      (configuration.model program context) context :=
  GeneratedMain.contract program base context configuration.layer

/--
Diagnostic reporting supplied by the configured runtime for one concretely
represented error result.
-/
def Config.resultShowError
    {base : Runtime.Interface}
    (configuration : Config base)
    (program : CheckedProgram)
    (context : ToClight.Context)
    {result memory error}
    (representation :
      Representation.Result configuration.ids result memory
        (.error error)) :
    GeneratedMainRuntimeContract.PreservingExecution
      (configuration.model program context) context
      .resultShowError [result] memory :=
  (configuration.contract program context).resultShowError representation

end LeanCodegen.CompCert.V318.Concrete.Runtime.GeneratedMain.Configuration
