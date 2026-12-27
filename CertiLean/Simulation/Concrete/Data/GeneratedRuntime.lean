/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.Simulation.Concrete.Data.Runtime
public import CertiLean.Simulation.Concrete.Layers.Closure
public import CertiLean.Simulation.Concrete.Layers.RefCountFunctional

/-!
# The runtime of generated programs and its functional external calls

`GeneratedRuntime base program ids` is the one runtime of generated programs: the five data
layers of `DataRuntime` (constructor allocation and object setters, scalar boxing,
`lean_is_scalar`, the scalar setters, the reference-count calls and `lean_del_object`) over the
closure layer (`lean_alloc_closure`, `lean_closure_set`) over `base`. The runtime of the closed
end-to-end theorems is `GeneratedRuntime Runtime.Interface.empty program dispatcherIds`
(`EndToEnd.dispatcher_eq_generatedRuntime`).

* `GeneratedRuntime.Payload`: the external functions whose calls are functional, the payloads of
  `RefCountRuntimeLayer.Payload` (`lean_inc`, `lean_inc_ref`, `lean_inc_n`, `lean_inc_ref_n`,
  `lean_dec_ref_cold`, `lean_del_object`), `lean_alloc_ctor` (`lean.h:864-869`, after
  `lean_alloc_ctor_memory`, `lean.h:550-571`, and `lean_alloc_small_object`, `lean.h:527-548`),
  `lean_ctor_set`, `lean_is_scalar` (`lean.h:366`) and `lean_box_uint32` (`lean.h:3225`, whose
  64-bit branch returns `lean_box(v)` and does not allocate);
* `GeneratedRuntime.ExcludesOn base`: `base` has no transition for a payload;
* `ConstructorAllocationMemory.functional`, `ConstructorRuntimeLayer.Call.functional`,
  `IsScalarRuntimeLayer.Call.functional`, `ScalarBoxingRuntimeLayer.Call.functional_uint32`: the
  allocation, the object setter, the scalar test and `lean_box_uint32` are unique;
* `GeneratedRuntime.externalsFunctional`: under `ExcludesOn base`, the external calls of the
  payloads in `clightModel program' (GeneratedRuntime base program ids)` are functional
  (`ClightSemantics.ExternalsFunctional`), the premise of total correctness
  (`totalCorrect_of_externalCallsClosed_values`).

`lean_inc_ref_huge_n` (`lean.h:711`) is not an external call of the generated program: the rule
of `lean_inc_ref_n` covers it (`RefCountRuntimeLayer.IncrementMemory` through
`RcModel.incRefHugeN`). The calls of the scalar setter and closure layers, and the allocating
boxings of the scalar boxing layer (`lean_box_uint64`, `lean_box_usize`, `lean_box_float`,
`lean_box_float32`), are not payloads.

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-- The runtime of generated programs over `base`: the five data layers of `DataRuntime` over the
closure layer over `base`. -/
abbrev GeneratedRuntime (base : Runtime.Interface) (program : CheckedProgram)
    (ids : ProjectionHeaderClight.Identifiers) : Runtime.Interface :=
  DataRuntime (ClosureRuntimeLayer.extend base) program ids

/-- **The memory effect of `lean_alloc_ctor` is unique.** Two `ConstructorAllocationMemory`
transitions from the same memory with the same tag, object field count and scalar area size
`constructorScalarBytes` reach the same memory (a runtime-model fact, no compilation claim). -/
theorem ConstructorAllocationMemory.functional {memory finalMemory finalMemory' : Memory.State}
    {tag objectFields usizeFields scalarBytes usizeFields' scalarBytes' : Nat}
    (h : ConstructorAllocationMemory memory finalMemory tag objectFields usizeFields scalarBytes)
    (h' :
      ConstructorAllocationMemory memory finalMemory' tag objectFields usizeFields' scalarBytes')
    (bytes :
      constructorScalarBytes usizeFields scalarBytes =
        constructorScalarBytes usizeFields' scalarBytes') :
    finalMemory = finalMemory' := by
  obtain ⟨_, store, _, load, header⟩ := h
  obtain ⟨_, store', _, load', header'⟩ := h'
  unfold constructorAllocationBytes at store store'
  rw [bytes] at store
  cases Option.some.inj (store.symm.trans store')
  cases Value.int.inj (Option.some.inj (load.symm.trans load'))
  exact Option.some.inj (header.symm.trans header')

/-- Close a goal that equates two runtime externals with different emitted names: unfold the
external functions of the data and closure layers to their emitted names. A scoped tactic: the
per-layer name lemmas of `Simulation.Dispatcher` (`EndToEnd.closure_nonReleaseName` and the four
others) use it too. -/
scoped macro "distinct_externals" : tactic =>
  `(tactic| simp_all [ToClight.externalFunction_eq, ConstructorAllocation.external,
      ObjectSet.setterExternal, ScalarBoxing.boxExternal,
      AdaptedHeader.isScalar, ScalarSetRuntimeLayer.scalarExternal,
      ScalarSetRuntimeLayer.usizeExternal, ScalarSetRuntimeLayer.setTagExternal,
      RefCountRuntimeLayer.unaryExternal, RefCountRuntimeLayer.countedExternal,
      RefCountRuntimeLayer.knownExternal,
      ObjectSetHeaderClight.setterName,
      Correspondence.ScalarFieldType.update,
      Correspondence.ScalarBoxingType.boxOperation,
      Correspondence.ScalarBoxingType.supported,
      Correspondence.SupportedType.boxOperation,
      AllocatingBoxedScalar.boxingType,
      ClosureRuntimeLayer.allocationExternal, ClosureRuntimeLayer.setterExternal,
      PartialApplicationHeaderClight.allocationName, PartialApplicationHeaderClight.setterName])

/-- **The constructor calls are functional.** Two transitions of `lean_alloc_ctor` or
`lean_ctor_set` on the same external function, arguments and memory have the same trace, result
and final memory: the tag, field count, scalar area size and field index are read from their
`UInt32` arguments below `UInt32.size` (the allocation bounds of `lean.h` are below it; a
runtime-model fact, no compilation claim). -/
theorem ConstructorRuntimeLayer.Call.functional {base : Runtime.Interface}
    {program : CheckedProgram} {ids : ProjectionHeaderClight.Identifiers}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace trace' : base.Trace} {result result' : Value} {finalMemory finalMemory' : Memory.State}
    (h : ConstructorRuntimeLayer.Call base program ids external arguments memory trace result
      finalMemory)
    (h' : ConstructorRuntimeLayer.Call base program ids external arguments memory trace' result'
      finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  cases h with
  | allocation tagFit objectFieldsFit scalarBytesFit external_eq arguments_eq trace_eq result_eq
      transition =>
    cases h' with
    | allocation tagFit' objectFieldsFit' scalarBytesFit' _ arguments_eq' trace_eq' result_eq'
        transition' =>
      subst arguments_eq trace_eq trace_eq' result_eq result_eq'
      simp only [constructorScalarSizeValue, constructorNaturalValue, List.cons.injEq,
        Value.int.injEq, and_true] at arguments_eq'
      obtain ⟨htag, hfields, hbytes⟩ := arguments_eq'
      cases RefCountRuntimeLayer.ofNat_inj_of_lt (Nat.lt_of_le_of_lt tagFit (by decide))
        (Nat.lt_of_le_of_lt tagFit' (by decide)) htag
      cases RefCountRuntimeLayer.ofNat_inj_of_lt (Nat.lt_trans objectFieldsFit (by decide))
        (Nat.lt_trans objectFieldsFit' (by decide)) hfields
      exact ⟨rfl, rfl,
        transition.functional transition' (RefCountRuntimeLayer.ofNat_inj_of_lt
          (Nat.lt_trans scalarBytesFit (by decide)) (Nat.lt_trans scalarBytesFit' (by decide))
          hbytes)⟩
    | setter _ external_eq' => subst external_eq; distinct_externals
  | setter indexFit external_eq arguments_eq trace_eq result_eq assignment =>
    cases h' with
    | allocation _ _ _ external_eq' => subst external_eq; distinct_externals
    | setter indexFit' _ arguments_eq' trace_eq' result_eq' assignment' =>
      subst arguments_eq trace_eq trace_eq' result_eq result_eq'
      simp only [constructorNaturalValue, List.cons.injEq, Value.pointer.injEq,
        Value.int.injEq, and_true] at arguments_eq'
      obtain ⟨rfl, hindex, rfl⟩ := arguments_eq'
      cases RefCountRuntimeLayer.ofNat_inj_of_lt indexFit indexFit' hindex
      exact ⟨rfl, rfl, Option.some.inj (assignment.symm.trans assignment')⟩

/-- **`lean_is_scalar` is functional.** Two transitions of the scalar test on the same arguments
and memory have the same trace, result and final memory (a runtime-model fact, no claim
level). -/
theorem IsScalarRuntimeLayer.Call.functional {base : Runtime.Interface}
    {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace trace' : base.Trace} {result result' : Value} {finalMemory finalMemory' : Memory.State}
    (h : IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory)
    (h' : IsScalarRuntimeLayer.Call base external arguments memory trace' result' finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl, rfl⟩

/-- **`lean_box_uint32` is functional.** Two transitions of the scalar-boxing layer on
`lean_box_uint32` with the same arguments and memory have the same trace, result and final memory:
the call does not allocate, it returns the tagged word of its argument in the same memory (the
64-bit branch `lean_box(v)` of `lean_box_uint32`, `lean.h:3225-3235`) (a runtime-model fact, no
claim level). -/
theorem ScalarBoxingRuntimeLayer.Call.functional_uint32 {base : Runtime.Interface}
    {arguments : List Value} {memory : Memory.State} {trace trace' : base.Trace}
    {result result' : Value} {finalMemory finalMemory' : Memory.State}
    (h : ScalarBoxingRuntimeLayer.Call base
      (ScalarBoxing.boxExternal LP64ClightContext.context .uint32) arguments memory trace result
      finalMemory)
    (h' : ScalarBoxingRuntimeLayer.Call base
      (ScalarBoxing.boxExternal LP64ClightContext.context .uint32) arguments memory trace'
      result' finalMemory') :
    trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  cases h with
  | uint32 _ arguments_eq trace_eq result_eq finalMemory_eq =>
    cases h' with
    | uint32 _ arguments_eq' trace_eq' result_eq' finalMemory_eq' =>
      subst trace_eq trace_eq' result_eq result_eq' finalMemory_eq finalMemory_eq'
      rw [arguments_eq] at arguments_eq'
      cases arguments_eq'
      exact ⟨rfl, rfl, rfl⟩
    | allocating => cases ‹AllocatingBoxedScalar› <;> distinct_externals
  | allocating => cases ‹AllocatingBoxedScalar› <;> distinct_externals

namespace GeneratedRuntime

/-- The external functions of the generated runtime whose calls are functional: the payloads of
`RefCountRuntimeLayer.Payload`, `lean_alloc_ctor`, `lean_ctor_set`, `lean_is_scalar` and
`lean_box_uint32` (a definition of the runtime model, no compilation claim). -/
def Payload (external : Clight.ExternalFunction) : Prop :=
  RefCountRuntimeLayer.Payload external ∨
    external = ConstructorAllocation.external LP64ClightContext.context ∨
    external = ObjectSet.setterExternal LP64ClightContext.context ∨
    external = AdaptedHeader.isScalar ∨
    external = ScalarBoxing.boxExternal LP64ClightContext.context .uint32

/-- The base `base` of a generated runtime has no transition for a payload. -/
structure ExcludesOn (base : Runtime.Interface) : Prop where
  /-- No call of a payload is a transition of `base`. -/
  excluded :
    ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
      {trace : base.Trace} {result : Value} {finalMemory : Memory.State},
      Payload external →
        ¬ base.externalCall external arguments memory trace result finalMemory

variable {base : Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {external : Clight.ExternalFunction}
  {arguments : List Value} {memory finalMemory : Memory.State} {trace : base.Trace}
  {result : Value}

private theorem closure_not_payload (payload : Payload external)
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    False := by
  rcases payload with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
    cases call <;> distinct_externals

/-- The external function of a scalar-boxing call of a payload is `lean_box_uint32`. -/
theorem scalarBoxing_external (payload : Payload external)
    (call : ScalarBoxingRuntimeLayer.Call base external arguments memory trace result
      finalMemory) :
    external = ScalarBoxing.boxExternal LP64ClightContext.context .uint32 := by
  rcases payload with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
    (cases call
     · distinct_externals
     · cases ‹AllocatingBoxedScalar› <;> distinct_externals)

private theorem scalarSet_not_payload (payload : Payload external)
    (call : ScalarSetRuntimeLayer.Call base program external arguments memory trace result
      finalMemory) : False := by
  rcases payload with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl | rfl <;>
    (cases call
     · cases ‹Correspondence.ScalarFieldType› <;> distinct_externals
     all_goals distinct_externals)

/-- The external function of a constructor call is `lean_alloc_ctor` or `lean_ctor_set`. -/
private theorem constructor_external
    (call : ConstructorRuntimeLayer.Call base program ids external arguments memory trace result
      finalMemory) :
    external = ConstructorAllocation.external LP64ClightContext.context ∨
      external = ObjectSet.setterExternal LP64ClightContext.context := by
  cases call with
  | allocation _ _ _ external_eq => exact .inl external_eq
  | setter _ external_eq => exact .inr external_eq

/-- The external function of a scalar test is `lean_is_scalar`. -/
private theorem isScalar_external
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    external = AdaptedHeader.isScalar := by
  cases call <;> rfl

/-- A call of a payload in the generated runtime is a constructor call, a scalar boxing, a scalar
test or a reference-count call, when `base` has no transition for it. -/
theorem call_cases (excludes : ExcludesOn base) (payload : Payload external)
    (call :
      (GeneratedRuntime base program ids).externalCall external arguments memory trace result
        finalMemory) :
    ConstructorRuntimeLayer.Call (ClosureRuntimeLayer.extend base) program ids external
        arguments memory trace result finalMemory ∨
      ScalarBoxingRuntimeLayer.Call
          (ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend base) program ids)
          external arguments memory trace result finalMemory ∨
      IsScalarRuntimeLayer.Call
          (ScalarBoxingRuntimeLayer.extend
            (ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend base) program ids))
          external arguments memory trace result finalMemory ∨
      RefCountRuntimeLayer.Call
          (ScalarSetRuntimeLayer.extend
            (IsScalarRuntimeLayer.extend
              (ScalarBoxingRuntimeLayer.extend
                (ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend base) program ids)))
            program)
          external arguments memory trace result finalMemory := by
  rcases call with (((((call | call) | call) | call) | call) | call) | call
  · exact absurd call (excludes.excluded payload)
  · exact (closure_not_payload payload call).elim
  · exact .inl call
  · exact .inr (.inl call)
  · exact .inr (.inr (.inl call))
  · exact (scalarSet_not_payload payload call).elim
  · exact .inr (.inr (.inr call))

/-- **The payload calls of the generated runtime are functional.** In
`clightModel program' (GeneratedRuntime base program ids)`, two calls of an external function of
`Payload` on the same arguments and memory have the same trace, result and final memory, when
`base` has no transition for a payload (`ExcludesOn`): the `ExternalsFunctional` premise of level
(3) (a runtime-model fact, no compilation claim). -/
theorem externalsFunctional {program' : CheckedProgram} (excludes : ExcludesOn base) :
    ClightSemantics.ExternalsFunctional (clightModel program' (GeneratedRuntime base program ids))
      Payload := by
  intro external arguments memory trace trace' result result' finalMemory finalMemory'
    payload h h'
  rcases call_cases excludes payload h with h | h | h | h <;>
    rcases call_cases excludes payload h' with h' | h' | h' | h'
  · exact ConstructorRuntimeLayer.Call.functional (base := ClosureRuntimeLayer.extend base) h h'
  · have := scalarBoxing_external payload h'
    rcases constructor_external h with rfl | rfl <;> distinct_externals
  · rcases constructor_external h with rfl | rfl <;>
      (have := isScalar_external h'; distinct_externals)
  · have := h'.payload
    rcases constructor_external h with rfl | rfl <;>
      (unfold RefCountRuntimeLayer.Payload at this; distinct_externals)
  · have := scalarBoxing_external payload h
    rcases constructor_external h' with rfl | rfl <;> distinct_externals
  · obtain rfl := scalarBoxing_external payload h
    exact ScalarBoxingRuntimeLayer.Call.functional_uint32
      (base := ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend base) program ids) h h'
  · have := scalarBoxing_external payload h
    rw [isScalar_external h'] at this
    distinct_externals
  · have := h'.payload
    rw [scalarBoxing_external payload h] at this
    unfold RefCountRuntimeLayer.Payload at this
    distinct_externals
  · rcases constructor_external h' with rfl | rfl <;>
      (have := isScalar_external h; distinct_externals)
  · have := scalarBoxing_external payload h'
    rw [isScalar_external h] at this
    distinct_externals
  · exact IsScalarRuntimeLayer.Call.functional
      (base := ScalarBoxingRuntimeLayer.extend
        (ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend base) program ids)) h h'
  · have := h'.payload
    rw [isScalar_external h] at this
    unfold RefCountRuntimeLayer.Payload at this
    distinct_externals
  · have := h.payload
    rcases constructor_external h' with rfl | rfl <;>
      (unfold RefCountRuntimeLayer.Payload at this; distinct_externals)
  · have := h.payload
    rw [scalarBoxing_external payload h'] at this
    unfold RefCountRuntimeLayer.Payload at this
    distinct_externals
  · have := h.payload
    rw [isScalar_external h'] at this
    unfold RefCountRuntimeLayer.Payload at this
    distinct_externals
  · exact RefCountRuntimeLayer.Call.functional
      (base := ScalarSetRuntimeLayer.extend
        (IsScalarRuntimeLayer.extend
          (ScalarBoxingRuntimeLayer.extend
            (ConstructorRuntimeLayer.extend (ClosureRuntimeLayer.extend base) program ids)))
        program) h h'

end GeneratedRuntime

end CertiLean.CompCert.V318.Concrete.Runtime
