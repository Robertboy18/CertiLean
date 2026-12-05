/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/
import BridgeGeneralEntry
import BridgeShortPath
import LeanCodegen.EndToEnd.WrapOf.IncludesFor
import LeanCodegen.EndToEnd.RocqExport

/-!
# The `wrapOf` field entry for the Rocq composition (a program that calls the runtime)

`EndToEnd.WrapOf.checked` is the program of `wrapOf x := wrap x` and `wrap x := some x`: the C
function of `wrapOf` calls the one of `wrap`, which calls three external functions of the
generated runtime (`lean_box_uint32`, `lean_alloc_ctor`, `lean_ctor_set`). Its entry reads
field `0` of the object that the call returns:
`int lean_codegen_entry(void) { $3 = wrapOf(x); return lean_unbox(lean_ctor_get($3, 0)); }`
(`EntryPointClight.callFieldEntry`). The Rocq theorem `wrapof_field_behaves`
(compose/ContractEntry.v) is `main_runs_behaves_records` at this program.

This file is compiled outside the Lake build, as `ToneEntryStatement.lean` is, and exports only
the literals and the statements `WrapOfFieldRunsAt` and `FieldRunsOfRules`; the proofs are not
exported (compose/run.sh binds `fieldRunsOfRules` to `FieldRunsOfRules`: bind_statement.py).

* `wrapOfInput`, `wrapOfCallee`, `wrapOfFunction`: the input of `checked`, the identifier of
  `wrapOf`'s C function and that function, as literals of `RocqExport.assembled?`
  (`wrapOf_checked_input`, `wrapOf_identifier` and `wrapOf_lowered_function`: one application
  each of the general `BridgeGeneralEntry.input_of_assembled` and `function_of_assembled`).
* `wrapOfFieldMain x`: the entry function on the word `x`.
* `WrapOfFieldRunsAt runtime`: at every word `x`, `BridgeGeneralEntry.MainRunsAt` at
  `wrapOfInput`, `lean_codegen_entry`, `wrapOfFieldMain x`, the result `x` and `runtime`.
* `wrapOfFieldRuns`: Lean's kernel proves `WrapOfFieldRunsAt runtime` at every runtime interface
  `runtime` with `EndToEnd.WrapOf.IncludesFor runtime ids` (the helper contracts at the three
  external functions), from `EndToEnd.WrapOf.wrapOfEntry_runs`. One program, every word, every
  runtime interface with `IncludesFor`.
* `boxUInt32External`, `allocCtorExternal`, `ctorSetExternal`: the three external functions of
  `EndToEnd.WrapOf.CalledExternal` as literals, and `BoxRule`, `AllocRule`, `SetRule`: the rules of
  the generated runtime at them (`ScalarBoxingRuntimeLayer.Call.uint32`,
  `ConstructorRuntimeLayer.Call.allocation` and `.setter`, SC/Layers.lean) written out over the
  literals, so that the exported statements do not reach `LP64ClightContext.context` (whose
  closure reaches `String.toList` and Lean core's UTF-8 lemmas, which Rocq's kernel does not check
  in time).
* `externalRules`: the rule table of the generated runtime, one entry per external function at
  which one of its runtime layers has a call, keyed by the literal (26 entries): the three above,
  `lean_is_scalar` (`IsScalarRule`, `IsScalarRuntimeLayer.Call`), the eight reference-count
  externals `lean_inc`, `lean_inc_ref`, `lean_inc_n`, `lean_inc_ref_n`, `lean_dec_ref_cold`,
  `lean_del_object`, `lean_dec` and `lean_dec_ref` (`IncRule` to `DecRefRule`,
  `RefCountRuntimeLayer.Call`), `lean_alloc_closure` and `lean_closure_set` (`ClosureAllocRule`,
  `ClosureSetRule`, `ClosureRuntimeLayer.Call`), the six scalar setters, `lean_ctor_set_usize` and
  `lean_ctor_set_tag` (`ScalarSetRule`, `UsizeSetRule`, `SetTagRule`,
  `ScalarSetRuntimeLayer.Call`) and the four allocating boxes `lean_box_uint64`, `lean_box_usize`,
  `lean_box_float` and `lean_box_float32` (`AllocBoxRule`, `ScalarBoxingRuntimeLayer.Call`).
  `RulesOn E runtime`: `runtime` has the table's rule at every external function of `E` that has
  an entry. The closure of `RulesOn` (3209 constants) does not reach `LP64ClightContext.context`
  or `String.toList` (`audit/bridge/scripts/Closure.lean`).
* `includesOn_of_externalRules`: a runtime with the table's rules at `E` includes the generated
  runtime over it at `E` (`GeneratedRuntime.IncludesOn E`), at every `E`, checked program and
  identifiers; so at `Source.Claim.CalledExternals program functions` for every program.
* `WrapOfExternal`: `wrapOf`'s three externals as the table's literals (`calledExternal_iff`:
  `EndToEnd.WrapOf.CalledExternal` is it).
* `FieldRunsOfRulesOn` and its proof `fieldRunsOfRulesOn`, the general run
  statement: at every runtime interface with the table's rules at `WrapOfExternal`
  (`RulesOn WrapOfExternal`), `WrapOfFieldRunsAt` (`wrapOfFieldRuns` at
  `includesOn_of_externalRules`). Its closure (4644 constants) is refused-free; compose/run.sh
  does not export it yet (its Rocq import stops at RefCountRuntimeLayer.FieldDrops). One program,
  every word.
* `FieldRunsOfRules` and its proof `fieldRunsOfRules`: at every runtime interface with the three
  rules, `WrapOfFieldRunsAt`, a corollary of `fieldRunsOfRulesOn` (`rulesOn_calledExternal`); kept
  because compose/WrapOfInternalize.v imports it.
-/

namespace BridgeWrapOf

open LeanCodegen LeanCodegen.CompCert.V318 LeanCodegen.CompCert.V318.Concrete
open LeanCodegen.EmitC.EntryPointClight

/-- `wrapOf`'s assembled program as a literal, from `RocqExport.assembled?` (the certificate's
own definitions are noncomputable). -/
kernel_eval wrapOfInput : Clight.ProgramInput :=
  EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 EndToEnd.WrapOf.recording

/-- The input of `wrapOf`'s checked program is `wrapOfInput` (`input_of_assembled`). -/
theorem wrapOf_checked_input : EndToEnd.WrapOf.checked.input = wrapOfInput :=
  BridgeGeneralEntry.input_of_assembled EndToEnd.WrapOf.evaluation_eq EndToEnd.WrapOf.valid
    EndToEnd.WrapOf.checks wrapOfInput_eq

/-- The C name of `wrapOf`'s function. -/
theorem wrapOf_function_name : EndToEnd.WrapOf.wrapOfFunction.definition.name =
    "lp_leanCodegen_LeanCodegen_EndToEnd_WrapOf_wrapOf" := by
  decide +kernel

/-- `wrapOf`'s identifier as a literal. -/
kernel_eval +compile wrapOfCallee : Clight.Ident :=
  EmitC.LP64ClightContext.sourceIdentifier "lp_leanCodegen_LeanCodegen_EndToEnd_WrapOf_wrapOf"

theorem wrapOf_identifier : EmitC.LP64ClightContext.sourceIdentifier
    EndToEnd.WrapOf.wrapOfFunction.definition.name = wrapOfCallee := by
  rw [← wrapOfCallee_eq, wrapOf_function_name]

/-- `wrapOf`'s Clight function as a literal: the internal function under `wrapOfCallee`. -/
kernel_eval wrapOfFunction : Clight.Function :=
  (EndToEnd.RocqExport.assembled? EndToEnd.Config.lp64 EndToEnd.WrapOf.recording).bind
    (BridgeGeneralEntry.internalFunction wrapOfCallee)

theorem wrapOf_lowered_function : EndToEnd.WrapOf.wrapOfLowered.function = wrapOfFunction :=
  BridgeGeneralEntry.function_of_assembled EndToEnd.WrapOf.evaluation_eq EndToEnd.WrapOf.valid
    EndToEnd.WrapOf.checks
    (wrapOf_identifier ▸ Source.Claim.lookup_of_namedFundef EndToEnd.WrapOf.namedFundef_wrapOf)
    wrapOfFunction_eq

/-- The entry `int lean_codegen_entry(void) { $3 = wrapOf(x); return
lean_unbox(lean_ctor_get($3, 0)); }` on the word `x`. -/
noncomputable def wrapOfFieldMain (x : UInt32) : Clight.Function :=
  callFieldEntry wrapOfCallee BridgeShortPath.entryTemp wrapOfFunction [.uint32 x] 0

/-- At every word `x`, every initial state at `runtime` of every checked program whose input is
`wrapOfInput` with `wrapOfFieldMain x` appended as `main` at `lean_codegen_entry` runs to a final
state with result `x` (`BridgeGeneralEntry.MainRunsAt`). -/
def WrapOfFieldRunsAt (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ x : UInt32, BridgeGeneralEntry.MainRunsAt wrapOfInput BridgeShortPath.entryIdentifier
    (wrapOfFieldMain x) x runtime

/-- Lean's kernel proves `WrapOfFieldRunsAt` at every runtime interface with
`EndToEnd.WrapOf.IncludesFor`: `EndToEnd.WrapOf.wrapOfEntry_runs` at the literals. -/
theorem wrapOfFieldRuns {runtime : Concrete.Runtime.Interface} {ids}
    (includes : EndToEnd.WrapOf.IncludesFor runtime ids) : WrapOfFieldRunsAt runtime := by
  intro x
  have fresh : BridgeShortPath.entryIdentifier ∉
      EndToEnd.WrapOf.checked.input.definitions.map Prod.fst := by
    rw [wrapOf_checked_input]
    decide +kernel
  have runs := EndToEnd.WrapOf.wrapOfEntry_runs runtime ids includes x
    (temp := BridgeShortPath.entryTemp) fresh
  rw [wrapOf_checked_input, wrapOf_identifier, wrapOf_lowered_function] at runs
  exact runs


/-! ## The rule table of the generated runtime, over literals

The external functions of the generated runtime that the table covers, as literals, and the rule
of the generated runtime at each, written out over the literals:
`ScalarBoxingRuntimeLayer.Call.uint32` (`BoxRule`), `ConstructorRuntimeLayer.Call.allocation`
(`AllocRule`, with the bounds `243`, `256` and `1024` of `RuntimeLimits.lean64`),
`ConstructorRuntimeLayer.Call.setter` (`SetRule`, at every composite environment and object
composite), `IsScalarRuntimeLayer.Call` (`IsScalarRule`), `RefCountRuntimeLayer.Call` (`IncRule`
to `DecRefRule`), `ClosureRuntimeLayer.Call` (`ClosureAllocRule`, `ClosureSetRule`),
`ScalarSetRuntimeLayer.Call` (`ScalarSetRule`, `UsizeSetRule`, `SetTagRule`, at every composite
environment) and `ScalarBoxingRuntimeLayer.Call.allocating` (`AllocBoxRule`). `externalRules` is
the table, one entry per external, keyed by the literal. The statements do not reach
`LP64ClightContext.context` (whose closure reaches `String.toList`). -/

/-- `lean_box_uint32`'s external function, as a literal. -/
kernel_eval boxUInt32External : Clight.ExternalFunction :=
  EmitC.ScalarBoxing.boxExternal EmitC.LP64ClightContext.context .uint32

/-- `lean_alloc_ctor`'s external function, as a literal. -/
kernel_eval allocCtorExternal : Clight.ExternalFunction :=
  EmitC.ConstructorAllocation.external EmitC.LP64ClightContext.context

/-- `lean_ctor_set`'s external function, as a literal. -/
kernel_eval ctorSetExternal : Clight.ExternalFunction :=
  EmitC.ObjectSet.setterExternal EmitC.LP64ClightContext.context

/-- `lean_is_scalar`'s external function, as a literal. -/
kernel_eval isScalarExternal : Clight.ExternalFunction := EmitC.AdaptedHeader.isScalar

/-- `lean_inc`'s external function, as a literal. -/
kernel_eval incExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.unaryExternal EmitC.LP64ClightContext.context "lean_inc"

/-- `lean_inc_ref`'s external function, as a literal. -/
kernel_eval incRefExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.unaryExternal EmitC.LP64ClightContext.context "lean_inc_ref"

/-- `lean_inc_n`'s external function, as a literal. -/
kernel_eval incNExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.countedExternal EmitC.LP64ClightContext.context "lean_inc_n"

/-- `lean_inc_ref_n`'s external function, as a literal. -/
kernel_eval incRefNExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.countedExternal EmitC.LP64ClightContext.context
    "lean_inc_ref_n"

/-- `lean_dec_ref_cold`'s external function, as a literal. -/
kernel_eval decRefColdExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.unaryExternal EmitC.LP64ClightContext.context
    "lean_dec_ref_cold"

/-- `lean_del_object`'s external function, as a literal. -/
kernel_eval delObjectExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.unaryExternal EmitC.LP64ClightContext.context
    "lean_del_object"

/-- `lean_dec`'s external function, as a literal. -/
kernel_eval decExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.unaryExternal EmitC.LP64ClightContext.context "lean_dec"

/-- `lean_dec_ref`'s external function, as a literal. -/
kernel_eval decRefExternal : Clight.ExternalFunction :=
  Concrete.Runtime.RefCountRuntimeLayer.unaryExternal EmitC.LP64ClightContext.context "lean_dec_ref"

/-- `lean_alloc_closure`'s external function, as a literal. -/
kernel_eval closureAllocExternal : Clight.ExternalFunction :=
  Concrete.Runtime.ClosureRuntimeLayer.allocationExternal EmitC.LP64ClightContext.context

/-- `lean_closure_set`'s external function, as a literal. -/
kernel_eval closureSetExternal : Clight.ExternalFunction :=
  Concrete.Runtime.ClosureRuntimeLayer.setterExternal EmitC.LP64ClightContext.context

/-- `lean_ctor_set_float`'s external function, as a literal. -/
kernel_eval ctorSetFloatExternal : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal EmitC.LP64ClightContext.context .float

/-- `lean_ctor_set_float32`'s external function, as a literal. -/
kernel_eval ctorSetFloat32External : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal EmitC.LP64ClightContext.context .float32

/-- `lean_ctor_set_uint8`'s external function, as a literal. -/
kernel_eval ctorSetUInt8External : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal EmitC.LP64ClightContext.context .uint8

/-- `lean_ctor_set_uint16`'s external function, as a literal. -/
kernel_eval ctorSetUInt16External : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal EmitC.LP64ClightContext.context .uint16

/-- `lean_ctor_set_uint32`'s external function, as a literal. -/
kernel_eval ctorSetUInt32External : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal EmitC.LP64ClightContext.context .uint32

/-- `lean_ctor_set_uint64`'s external function, as a literal. -/
kernel_eval ctorSetUInt64External : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.scalarExternal EmitC.LP64ClightContext.context .uint64

/-- `lean_ctor_set_usize`'s external function, as a literal. -/
kernel_eval ctorSetUsizeExternal : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.usizeExternal EmitC.LP64ClightContext.context

/-- `lean_ctor_set_tag`'s external function, as a literal. -/
kernel_eval ctorSetTagExternal : Clight.ExternalFunction :=
  Concrete.Runtime.ScalarSetRuntimeLayer.setTagExternal EmitC.LP64ClightContext.context

/-- `size_t`'s C type, as a literal. -/
kernel_eval sizeCType : Clight.CType :=
  EmitC.InitializationHeaderClight.sizeType EmitC.LP64ClightContext.context

/-- `lean_box_uint64`'s external function, as a literal. -/
kernel_eval boxUInt64External : Clight.ExternalFunction :=
  EmitC.ScalarBoxing.boxExternal EmitC.LP64ClightContext.context .uint64

/-- `lean_box_usize`'s external function, as a literal. -/
kernel_eval boxUSizeExternal : Clight.ExternalFunction :=
  EmitC.ScalarBoxing.boxExternal EmitC.LP64ClightContext.context .usize

/-- `lean_box_float`'s external function, as a literal. -/
kernel_eval boxFloatExternal : Clight.ExternalFunction :=
  EmitC.ScalarBoxing.boxExternal EmitC.LP64ClightContext.context .float

/-- `lean_box_float32`'s external function, as a literal. -/
kernel_eval boxFloat32External : Clight.ExternalFunction :=
  EmitC.ScalarBoxing.boxExternal EmitC.LP64ClightContext.context .float32

open Concrete.Runtime in
/-- `runtime` has every call of `lean_box_uint32`: on every word, in every memory, it returns the
tagged word and leaves the memory unchanged (`ScalarBoxingRuntimeLayer.Call.uint32`). -/
def BoxRule (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (value : UInt32) (memory : Memory.State),
    runtime.externalCall boxUInt32External [.int value] memory runtime.emptyTrace
      (.long (taggedWord value.toNat)) memory

open Concrete.Runtime in
/-- `runtime` has every call of `lean_alloc_ctor` within `lean.h`'s bounds (`tag ≤ 243`,
`num_objs < 256`, `scalar_sz < 1024`): every `ConstructorAllocationMemory` transition, with the
fresh block as the result (`ConstructorRuntimeLayer.Call.allocation`).  The transition is written
out as the two fields of `ConstructorAllocationMemoryCore` at the intermediate memory
`referenceCountMemory` and the carrier read back, without the structure, whose Rocq import
carries an unsafe-hierarchy flag. -/
def AllocRule (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (tag objectFields usizeFields scalarBytes : Nat)
    (memory referenceCountMemory finalMemory : Memory.State) (carrier : UInt32),
    tag ≤ 243 → objectFields < 256 → constructorScalarBytes usizeFields scalarBytes < 1024 →
    (constructorBlockMemory memory
        (constructorAllocationBytes objectFields usizeFields scalarBytes)).bind
      (fun blockMemory =>
        blockMemory.store .int32 memory.nextBlock 0 (.int Word32.one)) =
      some referenceCountMemory →
    referenceCountMemory.load .int32 memory.nextBlock 4 = some (.int carrier) →
    referenceCountMemory.store .int32 memory.nextBlock 4
        (.int (setHeaderTagOther carrier tag objectFields)) =
      some finalMemory →
    runtime.externalCall allocCtorExternal
      [constructorNaturalValue tag, constructorNaturalValue objectFields,
        constructorScalarSizeValue usizeFields scalarBytes]
      memory runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) finalMemory

open Concrete.Runtime in
/-- `runtime` has every call of `lean_ctor_set`: on every field index (a word), the assignment of
the argument at the field's offset `8 + 8 * index` (`Layout.constructorObjectFieldOffset`, by
`fieldOffset_eq`) through a pointer to the object composite, at every composite environment and
object composite (`ConstructorRuntimeLayer.Call.setter`). -/
def SetRule (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (composites : CompositeEnvironment) (objectComposite : Clight.Ident) (block : Block)
    (index : UInt32) (argument : Value) (memory finalMemory : Memory.State),
    Memory.assign composites (.pointer (.struct objectComposite Clight.noAttr) Clight.noAttr) memory block
      (UInt64.ofNat (8 + 8 * index.toNat)) .full argument finalMemory →
    runtime.externalCall ctorSetExternal [.pointer block Offset.zero, .int index, argument]
      memory runtime.emptyTrace .undefined finalMemory

/-- `runtime` has every call of `lean_is_scalar`: `1` on an odd word and `0` on a pointer at an
even offset, in every memory, which it leaves unchanged (`IsScalarRuntimeLayer.Call`). -/
def IsScalarRule (runtime : Concrete.Runtime.Interface) : Prop :=
  (∀ (memory : Memory.State) (word : UInt64), word % 2 = 1 →
    runtime.externalCall isScalarExternal [.long word] memory runtime.emptyTrace
      (.int (UInt32.ofNat 1)) memory) ∧
  ∀ (memory : Memory.State) (block : Block) (offset : Offset), offset % 2 = 0 →
    runtime.externalCall isScalarExternal [.pointer block offset] memory runtime.emptyTrace
      (.int (UInt32.ofNat 0)) memory

/-- `runtime` does nothing at `external` on an odd word, in every memory (the tagged-word calls
`taggedInc`, `taggedDel` and `taggedDec` of `RefCountRuntimeLayer.Call`). -/
def TaggedRule (external : Clight.ExternalFunction) (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (memory : Memory.State) (word : UInt64), word % 2 = 1 →
    runtime.externalCall external [.long word] memory runtime.emptyTrace .undefined memory

/-- `runtime` has at `external` every transition `effect memory block finalMemory` on an object
`block` (the object calls of `RefCountRuntimeLayer.Call`). -/
def HeapRule (external : Clight.ExternalFunction)
    (effect : Memory.State → Block → Memory.State → Prop) (runtime : Concrete.Runtime.Interface) :
    Prop :=
  ∀ (memory finalMemory : Memory.State) (block : Block), effect memory block finalMemory →
    runtime.externalCall external [.pointer block Offset.zero] memory runtime.emptyTrace .undefined
      finalMemory

open Concrete.Runtime in
/-- `runtime` has at the counted `external` the increment of an object's count by every amount
(`RefCountRuntimeLayer.Call.heapIncN`). -/
def HeapNRule (external : Clight.ExternalFunction) (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (memory finalMemory : Memory.State) (block : Block) (amount : UInt64),
    RefCountRuntimeLayer.IncrementMemory memory block amount.toUSize finalMemory →
    runtime.externalCall external [.pointer block Offset.zero, .long amount] memory
      runtime.emptyTrace .undefined finalMemory

open Concrete.Runtime in
/-- `runtime` has every call of `lean_inc`: nothing on an odd word, the increment by one of an
object's count (`RefCountRuntimeLayer.Call.taggedInc`, `heapInc`). -/
def IncRule (runtime : Concrete.Runtime.Interface) : Prop :=
  TaggedRule incExternal runtime ∧
    HeapRule incExternal (RefCountRuntimeLayer.IncrementMemory · · 1 ·) runtime

open Concrete.Runtime in
/-- `runtime` has every call of `lean_inc_ref`: the increment by one of an object's count
(`RefCountRuntimeLayer.Call.heapInc`). -/
def IncRefRule (runtime : Concrete.Runtime.Interface) : Prop :=
  HeapRule incRefExternal (RefCountRuntimeLayer.IncrementMemory · · 1 ·) runtime

/-- `runtime` has every call of `lean_inc_n`: nothing on an odd word, the increment of an object's
count by the amount (`RefCountRuntimeLayer.Call.taggedIncN`, `heapIncN`). -/
def IncNRule (runtime : Concrete.Runtime.Interface) : Prop :=
  (∀ (memory : Memory.State) (word amount : UInt64), word % 2 = 1 →
    runtime.externalCall incNExternal [.long word, .long amount] memory runtime.emptyTrace
      .undefined memory) ∧
  HeapNRule incNExternal runtime

/-- `runtime` has every call of `lean_inc_ref_n`: the increment of an object's count by the amount
(`RefCountRuntimeLayer.Call.heapIncN`). -/
def IncRefNRule (runtime : Concrete.Runtime.Interface) : Prop := HeapNRule incRefNExternal runtime

open Concrete.Runtime in
/-- `runtime` has every call of `lean_dec_ref_cold`: the release of an object
(`RefCountRuntimeLayer.ColdRelease`, `RefCountRuntimeLayer.Call.decRefCold`). -/
def DecRefColdRule (runtime : Concrete.Runtime.Interface) : Prop :=
  HeapRule decRefColdExternal RefCountRuntimeLayer.ColdRelease runtime

open Concrete.Runtime in
/-- `runtime` has every call of `lean_del_object`: nothing on an odd word, the free of a
constructor (`RefCountRuntimeLayer.ConstructorFree`, `RefCountRuntimeLayer.Call.taggedDel`,
`heapDel`). -/
def DelObjectRule (runtime : Concrete.Runtime.Interface) : Prop :=
  TaggedRule delObjectExternal runtime ∧
    HeapRule delObjectExternal RefCountRuntimeLayer.ConstructorFree runtime

open Concrete.Runtime in
/-- `runtime` has every call of `lean_dec`: nothing on an odd word, the effect of `lean_dec_ref` on
an object (`DecRefRuntimeLayer.Release`, `RefCountRuntimeLayer.Call.taggedDec`, `heapDec`). -/
def DecRule (runtime : Concrete.Runtime.Interface) : Prop :=
  TaggedRule decExternal runtime ∧ HeapRule decExternal DecRefRuntimeLayer.Release runtime

open Concrete.Runtime in
/-- `runtime` has every call of `lean_dec_ref`: its effect on an object
(`DecRefRuntimeLayer.Release`, `RefCountRuntimeLayer.Call.heapDec`). -/
def DecRefRule (runtime : Concrete.Runtime.Interface) : Prop :=
  HeapRule decRefExternal DecRefRuntimeLayer.Release runtime

open Concrete.Runtime in
/-- `runtime` has every call of `lean_alloc_closure`: the allocation of a closure object of every
arity below `UInt32.size` with fewer fixed arguments, the fresh block as the result
(`closureAllocationMemory`, `ClosureRuntimeLayer.Call.allocation`). -/
def ClosureAllocRule (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (function : Value) (arity numFixed : Nat) (memory finalMemory : Memory.State),
    0 < arity → numFixed < arity → arity < UInt32.size →
    closureAllocationMemory memory function arity numFixed = some finalMemory →
    runtime.externalCall closureAllocExternal
      [function, constructorNaturalValue arity, constructorNaturalValue numFixed] memory
      runtime.emptyTrace (.pointer memory.nextBlock Offset.zero) finalMemory

open Concrete.Runtime in
/-- `runtime` has every call of `lean_closure_set`: on a closure object (its tag read back) with
`numFixed` fixed arguments, the store of the argument at fixed index `index`
(`ClosureRuntimeLayer.Call.setter`). -/
def ClosureSetRule (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (block : Block) (index numFixed : Nat) (carrier : UInt32) (argument : Value)
    (memory finalMemory : Memory.State), index < numFixed → numFixed < 2 ^ 16 →
    memory.load .int32 block 4 = some (.int carrier) →
    Memory.extractBitfield .i32 .unsigned 24 8 carrier = UInt32.ofNat closureTag →
    memory.load .int16Unsigned block 18 = some (halfwordValue numFixed) →
    memory.store .int64 block (closureArgumentOffset index) argument = some finalMemory →
    runtime.externalCall closureSetExternal
      [.pointer block Offset.zero, constructorNaturalValue index, argument] memory
      runtime.emptyTrace .undefined finalMemory

open Concrete.Runtime EmitC in
/-- `runtime` has every call of the scalar setter `external` of the field type `type`: the
assignment of the value at the scalar offset `8 + offset` at the field's C type, at every
composite environment (`ScalarSetRuntimeLayer.Call.scalar`). -/
def ScalarSetRule (type : Correspondence.ScalarFieldType) (external : Clight.ExternalFunction)
    (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (composites : CompositeEnvironment) (block : Block) (offset : Nat) (value : Value)
    (memory finalMemory : Memory.State), offset < UInt32.size →
    Memory.assign composites (ScalarSetHeaderClight.clightValueType type) memory block
      (ScalarSetRuntimeLayer.scalarOffset offset) .full value finalMemory →
    runtime.externalCall external
      [.pointer block Offset.zero, constructorNaturalValue offset, value] memory
      runtime.emptyTrace .undefined finalMemory

open Concrete.Runtime in
/-- `runtime` has every call of `lean_ctor_set_usize`: the assignment of the value at the offset
of field `index` at `size_t`, at every composite environment
(`ScalarSetRuntimeLayer.Call.usize`). -/
def UsizeSetRule (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (composites : CompositeEnvironment) (block : Block) (index : Nat) (value : Value)
    (memory finalMemory : Memory.State), index < UInt32.size →
    Memory.assign composites sizeCType memory block (Layout.constructorObjectFieldOffset index)
      .full value finalMemory →
    runtime.externalCall ctorSetUsizeExternal
      [.pointer block Offset.zero, constructorNaturalValue index, value] memory
      runtime.emptyTrace .undefined finalMemory

open Concrete.Runtime EmitC in
/-- `runtime` has every call of `lean_ctor_set_tag`: the assignment of a tag below 256 to the
header's tag bit field, at every composite environment (`ScalarSetRuntimeLayer.Call.setTag`). -/
def SetTagRule (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (composites : CompositeEnvironment) (block : Block) (tag : UInt32)
    (memory finalMemory : Memory.State), tag.toNat < 256 →
    Memory.assign composites ProjectionHeaderClight.signedIntType memory block
      Layout.packedHeaderOffset (.bits .i32 .unsigned 24 8) (.int tag) finalMemory →
    runtime.externalCall ctorSetTagExternal [.pointer block Offset.zero, .int tag] memory
      runtime.emptyTrace .undefined finalMemory

open Concrete.Runtime EmitC in
/-- `runtime` has every call of the allocating box `external` of the boxing type `type`: the
allocation of a fresh box holding the scalar, the fresh block as the result
(`BoxedScalarAllocationMemory`, `ScalarBoxingRuntimeLayer.Call.allocating`). -/
def AllocBoxRule (type : Correspondence.ScalarBoxingType) (external : Clight.ExternalFunction)
    (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ (scalar : AllocatingBoxedScalar) (memory finalMemory : Memory.State),
    scalar.boxingType = type → BoxedScalarAllocationMemory memory finalMemory scalar →
    runtime.externalCall external [scalar.targetValue] memory runtime.emptyTrace
      (.pointer memory.nextBlock Offset.zero) finalMemory

/-- One entry of the rule table: an external function of the generated runtime, as a literal, and
the calls that a runtime interface has at it. -/
structure ExternalRule where
  external : Clight.ExternalFunction
  rule : Concrete.Runtime.Interface → Prop

/-- **The rule table of the generated runtime**, one entry per external function it covers, keyed
by the literal: `lean_box_uint32` (`BoxRule`), `lean_alloc_ctor` (`AllocRule`), `lean_ctor_set`
(`SetRule`), `lean_is_scalar` (`IsScalarRule`), the eight reference-count externals (`IncRule`
to `DecRefRule`), `lean_alloc_closure` and `lean_closure_set` (`ClosureAllocRule`,
`ClosureSetRule`), the six scalar setters, `lean_ctor_set_usize` and `lean_ctor_set_tag`
(`ScalarSetRule`, `UsizeSetRule`, `SetTagRule`) and the four allocating boxes (`AllocBoxRule`):
every external function that a runtime layer of the generated runtime has a call at. -/
noncomputable def externalRules : List ExternalRule :=
  [⟨boxUInt32External, BoxRule⟩, ⟨allocCtorExternal, AllocRule⟩, ⟨ctorSetExternal, SetRule⟩,
    ⟨isScalarExternal, IsScalarRule⟩, ⟨incExternal, IncRule⟩, ⟨incRefExternal, IncRefRule⟩,
    ⟨incNExternal, IncNRule⟩, ⟨incRefNExternal, IncRefNRule⟩,
    ⟨decRefColdExternal, DecRefColdRule⟩, ⟨delObjectExternal, DelObjectRule⟩,
    ⟨decExternal, DecRule⟩, ⟨decRefExternal, DecRefRule⟩,
    ⟨closureAllocExternal, ClosureAllocRule⟩, ⟨closureSetExternal, ClosureSetRule⟩,
    ⟨ctorSetFloatExternal, ScalarSetRule .float ctorSetFloatExternal⟩,
    ⟨ctorSetFloat32External, ScalarSetRule .float32 ctorSetFloat32External⟩,
    ⟨ctorSetUInt8External, ScalarSetRule .uint8 ctorSetUInt8External⟩,
    ⟨ctorSetUInt16External, ScalarSetRule .uint16 ctorSetUInt16External⟩,
    ⟨ctorSetUInt32External, ScalarSetRule .uint32 ctorSetUInt32External⟩,
    ⟨ctorSetUInt64External, ScalarSetRule .uint64 ctorSetUInt64External⟩,
    ⟨ctorSetUsizeExternal, UsizeSetRule⟩, ⟨ctorSetTagExternal, SetTagRule⟩,
    ⟨boxUInt64External, AllocBoxRule .uint64 boxUInt64External⟩,
    ⟨boxUSizeExternal, AllocBoxRule .usize boxUSizeExternal⟩,
    ⟨boxFloatExternal, AllocBoxRule .float boxFloatExternal⟩,
    ⟨boxFloat32External, AllocBoxRule .float32 boxFloat32External⟩]

/-- `runtime` has the rule of the table at every external function of `E` that has an entry. -/
def RulesOn (E : Clight.ExternalFunction → Prop) (runtime : Concrete.Runtime.Interface) : Prop :=
  ∀ entry ∈ externalRules, E entry.external → entry.rule runtime

theorem boxEntry : (⟨boxUInt32External, BoxRule⟩ : ExternalRule) ∈ externalRules := List.Mem.head _
theorem allocEntry : (⟨allocCtorExternal, AllocRule⟩ : ExternalRule) ∈ externalRules :=
  List.Mem.tail _ (List.Mem.head _)
theorem setEntry : (⟨ctorSetExternal, SetRule⟩ : ExternalRule) ∈ externalRules :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
theorem isScalarEntry : (⟨isScalarExternal, IsScalarRule⟩ : ExternalRule) ∈ externalRules :=
  List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
theorem incEntry : (⟨incExternal, IncRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem incRefEntry : (⟨incRefExternal, IncRefRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem incNEntry : (⟨incNExternal, IncNRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem incRefNEntry : (⟨incRefNExternal, IncRefNRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem decRefColdEntry :
    (⟨decRefColdExternal, DecRefColdRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem delObjectEntry : (⟨delObjectExternal, DelObjectRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem decEntry : (⟨decExternal, DecRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem decRefEntry : (⟨decRefExternal, DecRefRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem closureAllocEntry :
    (⟨closureAllocExternal, ClosureAllocRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem closureSetEntry :
    (⟨closureSetExternal, ClosureSetRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem setFloatEntry :
    (⟨ctorSetFloatExternal, ScalarSetRule .float ctorSetFloatExternal⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]
theorem setFloat32Entry :
    (⟨ctorSetFloat32External, ScalarSetRule .float32 ctorSetFloat32External⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]
theorem setUInt8Entry :
    (⟨ctorSetUInt8External, ScalarSetRule .uint8 ctorSetUInt8External⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]
theorem setUInt16Entry :
    (⟨ctorSetUInt16External, ScalarSetRule .uint16 ctorSetUInt16External⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]
theorem setUInt32Entry :
    (⟨ctorSetUInt32External, ScalarSetRule .uint32 ctorSetUInt32External⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]
theorem setUInt64Entry :
    (⟨ctorSetUInt64External, ScalarSetRule .uint64 ctorSetUInt64External⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]
theorem setUsizeEntry :
    (⟨ctorSetUsizeExternal, UsizeSetRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem setTagEntry :
    (⟨ctorSetTagExternal, SetTagRule⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem boxUInt64Entry :
    (⟨boxUInt64External, AllocBoxRule .uint64 boxUInt64External⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]
theorem boxUSizeEntry :
    (⟨boxUSizeExternal, AllocBoxRule .usize boxUSizeExternal⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem boxFloatEntry :
    (⟨boxFloatExternal, AllocBoxRule .float boxFloatExternal⟩ : ExternalRule) ∈ externalRules := by
  simp [externalRules]
theorem boxFloat32Entry :
    (⟨boxFloat32External, AllocBoxRule .float32 boxFloat32External⟩ : ExternalRule) ∈
      externalRules := by
  simp [externalRules]

open Concrete.Runtime in
/-- The offset of field `index` below `UInt32.size` is the word `8 + 8 * index`. -/
theorem fieldOffset_eq {index : Nat} (indexFit : index < UInt32.size) :
    Layout.constructorObjectFieldOffset index = UInt64.ofNat (8 + 8 * index) := by
  have small : Int.ofNat (8 + 8 * index) % (2 ^ 64 : Int) = Int.ofNat (8 + 8 * index) :=
    Int.emod_eq_of_lt (show (0 : Int) ≤ ((8 + 8 * index : Nat) : Int) by omega)
      (show ((8 + 8 * index : Nat) : Int) < 2 ^ 64 by simp [UInt32.size] at indexFit; omega)
  simp only [Layout.constructorObjectFieldOffset, Offset.ofInt]
  rw [small]
  rfl

open Concrete.Runtime EmitC EmitC.RuntimeRefinement in
/-- Close a goal that equates two runtime externals with different emitted names (the tactic of
`GeneratedRuntime.lean`). -/
local macro "distinct_externals" : tactic =>
  `(tactic| simp_all [ToClight.externalFunction_eq, ConstructorAllocation.external,
      ObjectSet.setterExternal, ScalarBoxing.boxExternal,
      AdaptedHeader.isScalar, ScalarSetRuntimeLayer.scalarExternal,
      ScalarSetRuntimeLayer.usizeExternal, ScalarSetRuntimeLayer.setTagExternal,
      RefCountRuntimeLayer.unaryExternal, RefCountRuntimeLayer.countedExternal,
      ObjectSetHeaderClight.setterName,
      ScalarSetRuntimeLayer.setterName,
      Correspondence.ScalarBoxingType.boxOperation,
      Correspondence.ScalarBoxingType.supported,
      Correspondence.SupportedType.boxOperation,
      AllocatingBoxedScalar.boxingType,
      ClosureRuntimeLayer.allocationExternal, ClosureRuntimeLayer.setterExternal,
      PartialApplicationHeaderClight.allocationName, PartialApplicationHeaderClight.setterName])

section Inversion

open Concrete.Runtime EmitC EmitC.RuntimeRefinement

variable {base : Concrete.Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {external : Clight.ExternalFunction}
  {arguments : List Value} {memory finalMemory : Memory.State} {trace : base.Trace}
  {result : Value}

/-- A closure call at an external of `E` is the table's rule there, over the literals. -/
theorem closure_rule {E : Clight.ExternalFunction → Prop} {runtime : Concrete.Runtime.Interface}
    (rules : RulesOn E runtime) {trace : runtime.Trace} (inE : E external)
    (call : ClosureRuntimeLayer.Call runtime external arguments memory trace result finalMemory) :
    runtime.externalCall external arguments memory trace result finalMemory := by
  cases call with
  | allocation arityPositive numFixedFit arityFit external_eq arguments_eq trace_eq result_eq
      transition =>
    subst external_eq arguments_eq trace_eq result_eq
    rw [closureAllocExternal_eq] at inE ⊢
    exact rules _ closureAllocEntry inE _ _ _ _ _ arityPositive numFixedFit arityFit transition
  | setter indexFit numFixedFit external_eq arguments_eq trace_eq result_eq headerRead tagRead
      fixedCountRead store =>
    subst external_eq arguments_eq trace_eq result_eq
    rw [closureSetExternal_eq] at inE ⊢
    exact rules _ closureSetEntry inE _ _ _ _ _ _ _ indexFit numFixedFit headerRead tagRead
      fixedCountRead store

/-- A scalar boxing at an external of `E` is the table's rule there, over the literals. -/
theorem boxing_rule {E : Clight.ExternalFunction → Prop} {runtime : Concrete.Runtime.Interface}
    (rules : RulesOn E runtime) {trace : runtime.Trace} (inE : E external)
    (call : ScalarBoxingRuntimeLayer.Call runtime external arguments memory trace result
      finalMemory) :
    runtime.externalCall external arguments memory trace result finalMemory := by
  cases call with
  | uint32 external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
    subst external_eq arguments_eq trace_eq result_eq finalMemory_eq
    rw [boxUInt32External_eq] at inE ⊢
    exact rules _ boxEntry inE _ _
  | allocating external_eq arguments_eq trace_eq result_eq transition =>
    subst external_eq arguments_eq trace_eq result_eq
    cases ‹AllocatingBoxedScalar› <;> simp only [AllocatingBoxedScalar.boxingType] at inE ⊢
    · rw [boxUInt64External_eq] at inE ⊢; exact rules _ boxUInt64Entry inE _ _ _ rfl transition
    · rw [boxUSizeExternal_eq] at inE ⊢; exact rules _ boxUSizeEntry inE _ _ _ rfl transition
    · rw [boxFloatExternal_eq] at inE ⊢; exact rules _ boxFloatEntry inE _ _ _ rfl transition
    · rw [boxFloat32External_eq] at inE ⊢; exact rules _ boxFloat32Entry inE _ _ _ rfl transition

/-- A scalar-setter call at an external of `E` is the table's rule there, over the literals. -/
theorem scalarSet_rule {E : Clight.ExternalFunction → Prop} {runtime : Concrete.Runtime.Interface}
    (rules : RulesOn E runtime) {trace : runtime.Trace} (inE : E external)
    (call : ScalarSetRuntimeLayer.Call runtime program external arguments memory trace result
      finalMemory) :
    runtime.externalCall external arguments memory trace result finalMemory := by
  cases call with
  | scalar type offsetFit external_eq arguments_eq trace_eq result_eq assignment =>
    subst external_eq arguments_eq trace_eq result_eq
    cases type
    · rw [ctorSetFloatExternal_eq] at inE ⊢
      exact rules _ setFloatEntry inE _ _ _ _ _ _ offsetFit assignment
    · rw [ctorSetFloat32External_eq] at inE ⊢
      exact rules _ setFloat32Entry inE _ _ _ _ _ _ offsetFit assignment
    · rw [ctorSetUInt8External_eq] at inE ⊢
      exact rules _ setUInt8Entry inE _ _ _ _ _ _ offsetFit assignment
    · rw [ctorSetUInt16External_eq] at inE ⊢
      exact rules _ setUInt16Entry inE _ _ _ _ _ _ offsetFit assignment
    · rw [ctorSetUInt32External_eq] at inE ⊢
      exact rules _ setUInt32Entry inE _ _ _ _ _ _ offsetFit assignment
    · rw [ctorSetUInt64External_eq] at inE ⊢
      exact rules _ setUInt64Entry inE _ _ _ _ _ _ offsetFit assignment
  | usize indexFit external_eq arguments_eq trace_eq result_eq assignment =>
    subst external_eq arguments_eq trace_eq result_eq
    rw [ctorSetUsizeExternal_eq] at inE ⊢
    rw [sizeCType_eq] at assignment
    exact rules _ setUsizeEntry inE _ _ _ _ _ _ indexFit assignment
  | setTag tagFit external_eq arguments_eq trace_eq result_eq assignment =>
    subst external_eq arguments_eq trace_eq result_eq
    rw [ctorSetTagExternal_eq] at inE ⊢
    exact rules _ setTagEntry inE _ _ _ _ _ tagFit assignment

/-- A scalar test is `lean_is_scalar`'s rule, over the literal. -/
theorem isScalar_cases
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    external = isScalarExternal ∧ trace = base.emptyTrace ∧ finalMemory = memory ∧
      ((∃ word : UInt64, word % 2 = 1 ∧ arguments = [.long word] ∧
          result = .int (UInt32.ofNat 1)) ∨
        ∃ (block : Block) (offset : Offset), offset % 2 = 0 ∧
          arguments = [.pointer block offset] ∧ result = .int (UInt32.ofNat 0)) := by
  cases call with
  | tagged odd => exact ⟨isScalarExternal_eq, rfl, rfl, .inl ⟨_, odd, rfl, rfl⟩⟩
  | heap even => exact ⟨isScalarExternal_eq, rfl, rfl, .inr ⟨_, _, even, rfl, rfl⟩⟩

/-- A constructor call is the allocation rule or the setter rule, over the literals. -/
theorem constructor_cases
    (call : ConstructorRuntimeLayer.Call base program ids external arguments memory trace result
      finalMemory) :
    (∃ tag objectFields usizeFields scalarBytes : Nat, tag ≤ 243 ∧ objectFields < 256 ∧
      constructorScalarBytes usizeFields scalarBytes < 1024 ∧ external = allocCtorExternal ∧
      arguments = [constructorNaturalValue tag, constructorNaturalValue objectFields,
        constructorScalarSizeValue usizeFields scalarBytes] ∧
      trace = base.emptyTrace ∧ result = .pointer memory.nextBlock Offset.zero ∧
      ConstructorAllocationMemory memory finalMemory tag objectFields usizeFields scalarBytes) ∨
    (∃ (block : Block) (index : Nat) (argument : Value), index < UInt32.size ∧
      external = ctorSetExternal ∧
      arguments = [.pointer block Offset.zero, constructorNaturalValue index, argument] ∧
      trace = base.emptyTrace ∧ result = .undefined ∧
      Memory.assign program.composites
        (.pointer (.struct ids.objectComposite Clight.noAttr) Clight.noAttr) memory block
        (Layout.constructorObjectFieldOffset index) .full argument finalMemory) := by
  cases call with
  | allocation tagFit objectFieldsFit scalarBytesFit external_eq arguments_eq trace_eq result_eq
      transition =>
    exact .inl ⟨_, _, _, _, tagFit, objectFieldsFit, scalarBytesFit,
      external_eq.trans allocCtorExternal_eq, arguments_eq, trace_eq, result_eq, transition⟩
  | setter indexFit external_eq arguments_eq trace_eq result_eq assignment =>
    exact .inr ⟨_, _, _, indexFit, external_eq.trans ctorSetExternal_eq, arguments_eq, trace_eq,
      result_eq, assignment⟩

/-- A reference-count call at an external of `E` is the table's rule there, over the literals. -/
theorem refCount_rule {E : Clight.ExternalFunction → Prop} {runtime : Concrete.Runtime.Interface}
    (rules : RulesOn E runtime) {trace : runtime.Trace} (inE : E external)
    (call : RefCountRuntimeLayer.Call runtime external arguments memory trace result finalMemory) :
    runtime.externalCall external arguments memory trace result finalMemory := by
  cases call with
  | taggedInc odd => rw [incExternal_eq] at inE ⊢; exact (rules _ incEntry inE).1 _ _ odd
  | taggedIncN odd => rw [incNExternal_eq] at inE ⊢; exact (rules _ incNEntry inE).1 _ _ _ odd
  | heapInc external_eq increment =>
    rcases external_eq with rfl | rfl
    · rw [incExternal_eq] at inE ⊢; exact (rules _ incEntry inE).2 _ _ _ increment
    · rw [incRefExternal_eq] at inE ⊢; exact rules _ incRefEntry inE _ _ _ increment
  | heapIncN external_eq increment =>
    rcases external_eq with rfl | rfl
    · rw [incNExternal_eq] at inE ⊢; exact (rules _ incNEntry inE).2 _ _ _ _ increment
    · rw [incRefNExternal_eq] at inE ⊢; exact rules _ incRefNEntry inE _ _ _ _ increment
  | decRefCold release =>
    rw [decRefColdExternal_eq] at inE ⊢; exact rules _ decRefColdEntry inE _ _ _ release
  | taggedDel odd =>
    rw [delObjectExternal_eq] at inE ⊢; exact (rules _ delObjectEntry inE).1 _ _ odd
  | heapDel free =>
    rw [delObjectExternal_eq] at inE ⊢; exact (rules _ delObjectEntry inE).2 _ _ _ free
  | taggedDec odd => rw [decExternal_eq] at inE ⊢; exact (rules _ decEntry inE).1 _ _ odd
  | heapDec external_eq release =>
    rcases external_eq with rfl | rfl
    · rw [decExternal_eq] at inE ⊢; exact (rules _ decEntry inE).2 _ _ _ release
    · rw [decRefExternal_eq] at inE ⊢; exact rules _ decRefEntry inE _ _ _ release

/-- **The rule table gives the inclusion, at every program.** A runtime with the rule of the table
at every external function of `E` (`RulesOn`) has every call of the generated runtime over it at
the externals of `E` (`GeneratedRuntime.IncludesOn E`), at every `E`, checked program and
identifiers. In particular at `E = Source.Claim.CalledExternals program functions`, the externals
that the functions of a program call, at every program: an external without an entry has no
call of the generated runtime's layers, so the inclusion there is the base's own call. -/
theorem includesOn_of_externalRules {E : Clight.ExternalFunction → Prop}
    {runtime : Concrete.Runtime.Interface} (rules : RulesOn E runtime)
    (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    GeneratedRuntime.IncludesOn E runtime program ids := by
  intro external arguments memory trace result finalMemory inE call
  rcases call with (((((call | call) | call) | call) | call) | call) | call
  · exact call
  · exact closure_rule rules inE call
  · rcases constructor_cases call with
      ⟨tag, objectFields, usizeFields, scalarBytes, tagFit, objectFieldsFit, scalarBytesFit, rfl,
        rfl, rfl, rfl, transition⟩ |
      ⟨block, index, argument, indexFit, rfl, rfl, rfl, rfl, assignment⟩
    · obtain ⟨referenceCountMemory, core⟩ := transition
      obtain ⟨carrier, load, store⟩ := core.packedHeaderStore
      exact rules _ allocEntry inE _ _ _ _ _ _ _ carrier tagFit objectFieldsFit
        scalarBytesFit core.referenceCountStore load store
    · have word : (UInt32.ofNat index).toNat = index := UInt32.toNat_ofNat_of_lt' indexFit
      exact rules _ setEntry inE _ _ _ (UInt32.ofNat index) _ _ _
        (by rw [word, ← fieldOffset_eq indexFit]; exact assignment)
  · exact boxing_rule rules inE (call.withCalls (calls := runtime.externalCall)
      (base := ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend runtime) program ids))
  · obtain ⟨rfl, rfl, rfl, ⟨word, odd, rfl, rfl⟩ | ⟨block, offset, even, rfl, rfl⟩⟩ :=
      isScalar_cases call
    · exact (rules _ isScalarEntry inE).1 _ _ odd
    · exact (rules _ isScalarEntry inE).2 _ _ _ even
  · exact scalarSet_rule rules inE (call.withCalls (calls := runtime.externalCall)
      (base := IsScalarRuntimeLayer.extend (ScalarBoxingRuntimeLayer.extend
        (ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend runtime) program ids))))
  · exact refCount_rule rules inE (call.withCalls (calls := runtime.externalCall)
      (base := ScalarSetRuntimeLayer.extend (IsScalarRuntimeLayer.extend
        (ScalarBoxingRuntimeLayer.extend
          (ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend runtime) program ids)))
        program))

end Inversion

open Concrete.Runtime EmitC in
/-- The three rules are the table's rules at `wrapOf`'s externals, which are the first three. -/
theorem rulesOn_calledExternal {runtime : Concrete.Runtime.Interface} (box : BoxRule runtime)
    (alloc : AllocRule runtime) (set : SetRule runtime) :
    RulesOn EndToEnd.WrapOf.CalledExternal runtime := by
  intro entry member called
  simp only [externalRules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact box
  · exact alloc
  · exact set
  all_goals
    exfalso
    simp only [← isScalarExternal_eq, ← incExternal_eq, ← incRefExternal_eq, ← incNExternal_eq,
      ← incRefNExternal_eq, ← decRefColdExternal_eq, ← delObjectExternal_eq, ← decExternal_eq,
      ← decRefExternal_eq, ← closureAllocExternal_eq, ← closureSetExternal_eq,
      ← ctorSetFloatExternal_eq, ← ctorSetFloat32External_eq, ← ctorSetUInt8External_eq,
      ← ctorSetUInt16External_eq, ← ctorSetUInt32External_eq, ← ctorSetUInt64External_eq,
      ← ctorSetUsizeExternal_eq, ← ctorSetTagExternal_eq, ← boxUInt64External_eq,
      ← boxUSizeExternal_eq, ← boxFloatExternal_eq, ← boxFloat32External_eq] at called
    rcases called with called | called | called <;> distinct_externals

/-- `wrapOf`'s externals as the table's literals, the keys of its first three entries: the
predicate `EndToEnd.WrapOf.CalledExternal` without `LP64ClightContext.context`. -/
def WrapOfExternal (external : Clight.ExternalFunction) : Prop :=
  external = boxUInt32External ∨ external = allocCtorExternal ∨ external = ctorSetExternal

/-- `EndToEnd.WrapOf.CalledExternal` is `WrapOfExternal`, by the three literals' equations. -/
theorem calledExternal_iff {external : Clight.ExternalFunction} :
    EndToEnd.WrapOf.CalledExternal external ↔ WrapOfExternal external := by
  simp only [EndToEnd.WrapOf.CalledExternal, WrapOfExternal, boxUInt32External_eq,
    allocCtorExternal_eq, ctorSetExternal_eq]

/-- **The general run statement**: at every runtime interface with the table's
rules at `wrapOf`'s externals (`RulesOn WrapOfExternal`), every word runs. Over the literals. -/
def FieldRunsOfRulesOn : Prop :=
  ∀ runtime : Concrete.Runtime.Interface, RulesOn WrapOfExternal runtime →
    WrapOfFieldRunsAt runtime

/-- Lean's kernel proves `FieldRunsOfRulesOn`: `wrapOfFieldRuns` at `includesOn_of_externalRules`
at `EndToEnd.WrapOf.CalledExternal`. -/
theorem fieldRunsOfRulesOn : FieldRunsOfRulesOn := fun _ rules =>
  wrapOfFieldRuns (ids := EndToEnd.dispatcherIds)
    (includesOn_of_externalRules (fun entry member called => rules entry member
      (calledExternal_iff.1 called)) EndToEnd.WrapOf.checked _)

/-- At every runtime interface with the three rules, every word runs: the old statement, kept
because WrapOfInternalize.v imports it. -/
def FieldRunsOfRules : Prop :=
  ∀ runtime : Concrete.Runtime.Interface, BoxRule runtime → AllocRule runtime → SetRule runtime →
    WrapOfFieldRunsAt runtime

/-- `FieldRunsOfRules` is a corollary of `FieldRunsOfRulesOn`: the three rules are the table's
rules at `wrapOf`'s externals (`rulesOn_calledExternal`). -/
theorem fieldRunsOfRules : FieldRunsOfRules := fun runtime box alloc set =>
  fieldRunsOfRulesOn runtime (fun entry member called =>
    rulesOn_calledExternal box alloc set entry member (calledExternal_iff.2 called))

end BridgeWrapOf

#print axioms BridgeWrapOf.wrapOf_checked_input
#print axioms BridgeWrapOf.wrapOf_lowered_function
#print axioms BridgeWrapOf.wrapOfFieldRuns
#print axioms BridgeWrapOf.includesOn_of_externalRules
#print axioms BridgeWrapOf.fieldRunsOfRulesOn
#print axioms BridgeWrapOf.fieldRunsOfRules
