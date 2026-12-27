/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Joseph George
-/

module

public import CertiLean.CompCert.V318.Concrete.Link
public import CertiLean.Simulation.Concrete.Data.GeneratedClosures

/-!
# The generated runtime has one result per call

A C function has one result and leaves one memory from the same arguments and memory. The runtime of
generated programs (`GeneratedRuntime`) is of this kind at all of its functions:

* `OneResult runtime functions`: the runtime has calls of the C functions `functions` only, and one
  result for each call. `OneResult.union`: calls of other functions with one result each can be
  added.
* `BoxedScalarAllocationMemory.functional`, `ScalarBoxingRuntimeLayer.Call.functional`,
  `ScalarSetRuntimeLayer.Call.functional`: the allocating boxes of scalars and the scalar setters
  have one result per call. The other layers have it in `GeneratedRuntime` and `GeneratedClosures`.
* `GeneratedRuntime.functions`: the C functions of the layers.
* `GeneratedRuntime.oneResult`: the generated runtime over a runtime without calls has one result
  per call.

`GeneratedRuntime.externalsFunctional` is about every base runtime, so it leaves out the functions
that a base may have.

Proof scope: facts of the runtime model, no claim about a source function.
-/

@[expose] public section

namespace CertiLean.CompCert.V318.Concrete.Runtime

open CertiLean.CompCert.V318
open CertiLean.CompCert.V318.Concrete
open CertiLean.EmitC
open CertiLean.EmitC.RuntimeRefinement

/-! ## Runtimes with one result per call -/

/-- **The runtime has one result per call**: two calls with the same function, arguments and memory
have the same trace, result and final memory. It has calls of the C functions `functions` only. -/
structure OneResult (runtime : Runtime.Interface) (functions : List Clight.ExternalFunction) :
    Prop where
  mem : ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace : runtime.Trace} {result : Value} {finalMemory : Memory.State},
      runtime.externalCall external arguments memory trace result finalMemory → external ∈ functions
  one : ∀ {external : Clight.ExternalFunction} {arguments : List Value} {memory : Memory.State}
    {trace trace' : runtime.Trace} {result result' : Value} {finalMemory finalMemory' : Memory.State},
      runtime.externalCall external arguments memory trace result finalMemory →
        runtime.externalCall external arguments memory trace' result' finalMemory' →
          trace = trace' ∧ result = result' ∧ finalMemory = finalMemory'

namespace OneResult

variable {runtime : Runtime.Interface} {functions : List Clight.ExternalFunction}

/-- A runtime without calls. -/
theorem empty : OneResult .empty [] :=
  ⟨fun call => False.elim call, fun call => False.elim call⟩

/-- **Calls of other functions with one result each can be added.** -/
theorem union (runs : OneResult runtime functions) {more : List Clight.ExternalFunction}
    {added : Clight.ExternalFunction → List Value → Memory.State → runtime.Trace → Value →
      Memory.State → Prop}
    (mem : ∀ {external arguments memory trace result finalMemory},
      added external arguments memory trace result finalMemory → external ∈ more)
    (one : ∀ {external arguments memory trace trace' result result' finalMemory finalMemory'},
      added external arguments memory trace result finalMemory →
        added external arguments memory trace' result' finalMemory' →
          trace = trace' ∧ result = result' ∧ finalMemory = finalMemory')
    (apart : ∀ external ∈ more, external ∉ functions) :
    OneResult (externalUnion runtime added) (functions ++ more) where
  mem call := by
    rcases call with call | call
    · exact List.mem_append_left _ (runs.mem call)
    · exact List.mem_append_right _ (mem call)
  one first second := by
    rcases first with first | first <;> rcases second with second | second
    · exact runs.one first second
    · exact absurd (runs.mem first) (apart _ (mem second))
    · exact absurd (runs.mem second) (apart _ (mem first))
    · exact one first second

/-- The external calls of such a runtime are functional, at every set of external functions: the
premise of total correctness. -/
theorem externalsFunctional (runs : OneResult runtime functions) (program : CheckedProgram)
    (E : Clight.ExternalFunction → Prop) :
    ClightSemantics.ExternalsFunctional (clightModel program runtime) E :=
  fun _ first second => runs.one first second

end OneResult

/-! ## The boxes of scalars and the scalar setters -/

/-- **The memory effect of an allocating box is unique**: the header of a new object and the store of
the scalar. -/
theorem BoxedScalarAllocationMemory.functional {memory finalMemory finalMemory' : Memory.State}
    {scalar : AllocatingBoxedScalar} (first : BoxedScalarAllocationMemory memory finalMemory scalar)
    (second : BoxedScalarAllocationMemory memory finalMemory' scalar) : finalMemory = finalMemory' := by
  obtain ⟨_, header, store⟩ := first
  obtain ⟨_, header', store'⟩ := second
  obtain rfl := header.functional header' rfl
  exact Option.some.inj (store.symm.trans store')

section Layers

variable {base : Runtime.Interface} {program : CheckedProgram}
  {ids : ProjectionHeaderClight.Identifiers} {external : Clight.ExternalFunction}
  {arguments : List Value} {memory finalMemory finalMemory' : Memory.State}
  {trace trace' : base.Trace} {result result' : Value}

/-- **The boxes of scalars are functional**: the function and the argument determine the scalar. -/
theorem ScalarBoxingRuntimeLayer.Call.functional
    (first : ScalarBoxingRuntimeLayer.Call base external arguments memory trace result finalMemory)
    (second : ScalarBoxingRuntimeLayer.Call base external arguments memory trace' result'
      finalMemory') : trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  cases first with
  | uint32 external_eq arguments_eq trace_eq result_eq finalMemory_eq =>
    subst external_eq
    exact functional_uint32 (.uint32 rfl arguments_eq trace_eq result_eq finalMemory_eq) second
  | allocating external_eq arguments_eq trace_eq result_eq transition =>
    rename_i scalar
    subst external_eq arguments_eq
    cases second with
    | uint32 external_eq' => cases scalar <;> distinct_externals
    | allocating external_eq' arguments_eq' trace_eq' result_eq' transition' =>
      rename_i scalar'
      obtain rfl : scalar = scalar' := by
        cases scalar <;> cases scalar' <;>
          simp only [AllocatingBoxedScalar.targetValue] at arguments_eq' <;> distinct_externals
      exact ⟨trace_eq.trans trace_eq'.symm, result_eq.trans result_eq'.symm,
        transition.functional transition'⟩

/-- **The scalar setters are functional**: the function determines the type of the field, and the
arguments the block, the offset and the value. -/
theorem ScalarSetRuntimeLayer.Call.functional
    (first : ScalarSetRuntimeLayer.Call base program external arguments memory trace result
      finalMemory)
    (second : ScalarSetRuntimeLayer.Call base program external arguments memory trace' result'
      finalMemory') : trace = trace' ∧ result = result' ∧ finalMemory = finalMemory' := by
  cases first with
  | scalar type offsetFit external_eq arguments_eq trace_eq result_eq assignment =>
    subst external_eq arguments_eq
    cases second with
    | scalar type' offsetFit' external_eq' arguments_eq' trace_eq' result_eq' assignment' =>
      obtain rfl : type = type' := by cases type <;> cases type' <;> first | rfl | distinct_externals
      simp only [constructorNaturalValue, List.cons.injEq, Value.pointer.injEq, Value.int.injEq,
        and_true] at arguments_eq'
      obtain ⟨rfl, offset, rfl⟩ := arguments_eq'
      cases RefCountRuntimeLayer.ofNat_inj_of_lt offsetFit offsetFit' offset
      exact ⟨trace_eq.trans trace_eq'.symm, result_eq.trans result_eq'.symm,
        Option.some.inj (assignment.symm.trans assignment')⟩
    | usize _ external_eq' => cases type <;> distinct_externals
    | setTag _ external_eq' => cases type <;> distinct_externals
  | usize indexFit external_eq arguments_eq trace_eq result_eq assignment =>
    subst external_eq arguments_eq
    cases second with
    | scalar type' _ external_eq' => cases type' <;> distinct_externals
    | usize indexFit' external_eq' arguments_eq' trace_eq' result_eq' assignment' =>
      simp only [constructorNaturalValue, List.cons.injEq, Value.pointer.injEq, Value.int.injEq,
        and_true] at arguments_eq'
      obtain ⟨rfl, index, rfl⟩ := arguments_eq'
      cases RefCountRuntimeLayer.ofNat_inj_of_lt indexFit indexFit' index
      exact ⟨trace_eq.trans trace_eq'.symm, result_eq.trans result_eq'.symm,
        Option.some.inj (assignment.symm.trans assignment')⟩
    | setTag _ external_eq' => distinct_externals
  | setTag tagFit external_eq arguments_eq trace_eq result_eq assignment =>
    subst external_eq arguments_eq
    cases second with
    | scalar type' _ external_eq' => cases type' <;> distinct_externals
    | usize _ external_eq' => distinct_externals
    | setTag tagFit' external_eq' arguments_eq' trace_eq' result_eq' assignment' =>
      simp only [List.cons.injEq, Value.pointer.injEq, Value.int.injEq, and_true] at arguments_eq'
      obtain ⟨rfl, rfl⟩ := arguments_eq'
      exact ⟨trace_eq.trans trace_eq'.symm, result_eq.trans result_eq'.symm,
        Option.some.inj (assignment.symm.trans assignment')⟩

/-! ## The C functions of the layers -/

/-- The C functions of the closure layer. -/
def ClosureRuntimeLayer.functions : List Clight.ExternalFunction :=
  [allocationExternal LP64ClightContext.context, setterExternal LP64ClightContext.context]

/-- The C functions of the constructor layer. -/
def ConstructorRuntimeLayer.functions : List Clight.ExternalFunction :=
  [ConstructorAllocation.external LP64ClightContext.context,
    ObjectSet.setterExternal LP64ClightContext.context]

/-- The C functions of the layer that boxes scalars. -/
def ScalarBoxingRuntimeLayer.functions : List Clight.ExternalFunction :=
  List.map (ScalarBoxing.boxExternal LP64ClightContext.context)
    [.uint32, .uint64, .usize, .float, .float32]

/-- The C functions of the scalar setters. -/
def ScalarSetRuntimeLayer.functions : List Clight.ExternalFunction :=
  List.map (scalarExternal LP64ClightContext.context)
      [.float, .float32, .uint8, .uint16, .uint32, .uint64] ++
    [usizeExternal LP64ClightContext.context, setTagExternal LP64ClightContext.context]

/-- The C functions of the reference-count layer. -/
def RefCountRuntimeLayer.functions : List Clight.ExternalFunction :=
  [unaryExternal LP64ClightContext.context "lean_inc",
    unaryExternal LP64ClightContext.context "lean_inc_ref",
    countedExternal LP64ClightContext.context "lean_inc_n",
    countedExternal LP64ClightContext.context "lean_inc_ref_n",
    unaryExternal LP64ClightContext.context "lean_dec_ref_cold",
    unaryExternal LP64ClightContext.context "lean_del_object",
    unaryExternal LP64ClightContext.context "lean_dec",
    unaryExternal LP64ClightContext.context "lean_dec_ref",
    knownExternal LP64ClightContext.context]

private theorem closure_mem
    (call : ClosureRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    external ∈ ClosureRuntimeLayer.functions := by
  cases call with
  | allocation _ _ _ external_eq => subst external_eq; exact .head _
  | setter _ _ external_eq => subst external_eq; exact .tail _ (.head _)

private theorem constructor_mem
    (call : ConstructorRuntimeLayer.Call base program ids external arguments memory trace result
      finalMemory) : external ∈ ConstructorRuntimeLayer.functions := by
  cases call with
  | allocation _ _ _ external_eq => subst external_eq; exact .head _
  | setter _ external_eq => subst external_eq; exact .tail _ (.head _)

private theorem boxing_mem
    (call : ScalarBoxingRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    external ∈ ScalarBoxingRuntimeLayer.functions := by
  cases call with
  | uint32 external_eq => subst external_eq; exact .head _
  | allocating external_eq =>
    subst external_eq
    refine List.mem_map.mpr ⟨_, ?_, rfl⟩
    cases ‹AllocatingBoxedScalar› <;> simp [AllocatingBoxedScalar.boxingType]

private theorem isScalar_mem
    (call : IsScalarRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    external ∈ [AdaptedHeader.isScalar] := by
  cases call <;> exact .head _

private theorem scalarSet_mem
    (call : ScalarSetRuntimeLayer.Call base program external arguments memory trace result
      finalMemory) : external ∈ ScalarSetRuntimeLayer.functions := by
  cases call with
  | scalar type _ external_eq =>
    subst external_eq
    refine List.mem_append_left _ (List.mem_map.mpr ⟨type, ?_, rfl⟩)
    cases type <;> simp
  | usize _ external_eq => subst external_eq; exact List.mem_append_right _ (.head _)
  | setTag _ external_eq => subst external_eq; exact List.mem_append_right _ (.tail _ (.head _))

private theorem refCount_mem
    (call : RefCountRuntimeLayer.Call base external arguments memory trace result finalMemory) :
    external ∈ RefCountRuntimeLayer.functions := by
  rcases call.payload with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;>
    simp [RefCountRuntimeLayer.functions]

end Layers

/-! ## The generated runtime -/

namespace GeneratedRuntime

/-- The C functions of the layers of the generated runtime. -/
def functions : List Clight.ExternalFunction :=
  [] ++ ClosureRuntimeLayer.functions ++ ConstructorRuntimeLayer.functions ++
    ScalarBoxingRuntimeLayer.functions ++ [AdaptedHeader.isScalar] ++
    ScalarSetRuntimeLayer.functions ++ RefCountRuntimeLayer.functions

/-- **The generated runtime over a runtime without calls has one result per call.** -/
theorem oneResult (program : CheckedProgram) (ids : ProjectionHeaderClight.Identifiers) :
    OneResult (GeneratedRuntime .empty program ids) functions := by
  refine .union (added := RefCountRuntimeLayer.Call _) ?_ refCount_mem
    RefCountRuntimeLayer.Call.functional (by decide +kernel)
  refine .union (added := ScalarSetRuntimeLayer.Call _ _) ?_ scalarSet_mem
    ScalarSetRuntimeLayer.Call.functional (by decide +kernel)
  refine .union (added := IsScalarRuntimeLayer.Call _) ?_ isScalar_mem
    IsScalarRuntimeLayer.Call.functional (by decide +kernel)
  refine .union (added := ScalarBoxingRuntimeLayer.Call _) ?_ boxing_mem
    ScalarBoxingRuntimeLayer.Call.functional (by decide +kernel)
  refine .union (added := ConstructorRuntimeLayer.Call _ _ _) ?_ constructor_mem
    ConstructorRuntimeLayer.Call.functional (by decide +kernel)
  exact .union (added := ClosureRuntimeLayer.Call _) .empty closure_mem
    ClosureRuntimeLayer.Call.functional (by decide +kernel)

end GeneratedRuntime

end CertiLean.CompCert.V318.Concrete.Runtime
